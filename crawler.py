#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
教育今日刊 · 自动数据抓取器（基础教育 · 幼儿园+义务教育 · 江苏聚焦版）
=================================================================
口径：只收录基础教育（幼儿园与义务教育阶段）内容；
高教、职教、高考、考研、留学等一律过滤，减少噪音、便于阅读。
「基础教育」同时是检索关键词，并归入「义务教育」分类。

数据源：
  1. RSS 源     ：新华网·教育、中新网·国内
  2. 聚合检索   ：Google News RSS / 必应新闻 RSS（关键词检索）
  3. 百度资讯   ：news.baidu.com 资讯搜索（境内网络可用）
  4. 微博       ：m.weibo.cn 搜索接口（用户生成内容，仅取元数据与摘要）
  5. 微信公众号 ：经搜狗微信检索（weixin.sogou.com，反爬较强，失败自动跳过）
  6. 江苏本地源 ：江苏省教育厅官网、江苏教育新闻网（列表页解析）

地域聚焦：
  - 命中江苏地名关键词的条目标记 region="江苏"
  - 默认排序：分类优先级 -> 江苏优先 -> 时间倒序
  - --region-only  只保留江苏相关条目

分类（五类，托育并入学前教育，基础教育归入义务教育）：
  学前教育 / 义务教育 / 教育政策 / 教师发展 / 家庭教育

输出 data.js（页面加载）与 data.json（接口/小程序）。
零第三方依赖，Python 3.8+ 标准库实现；单源失败不影响整体。

用法：
    python crawler.py                     # 抓取并写入当前目录
    python crawler.py --region-only       # 只要江苏内容
    python crawler.py --out-dir ./ --days 30 --max-per-day 24
    python crawler.py --dry-run           # 只打印，不写文件

环境变量（可选）：
    WEIBO_COOKIE   微博登录 Cookie 整串（提高微博源成功率）
    SOGOU_COOKIE   搜狗 Cookie（出现验证码时可填）

仅保存标题、摘要、来源、发布时间与原文链接等元数据，不做全文转载。
搜索引擎接口可能随时调整，单源失效时脚本自动跳过并在统计中注明；
请遵守目标站点服务条款与 robots.txt，控制抓取频率。
"""

import argparse
import atexit
import hashlib
import html
import json
import os
import re
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime

# ==================== 基础配置 ====================

BJT = timezone(timedelta(hours=8))
WEEK_CN = "一二三四五六日"
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/124.0 Safari/537.36 EduDailyCrawler/1.3")

CRAWL_INTERVAL = 0.8  # 每次请求间隔（秒），礼貌抓取

def _load_cookie_file(filename="cookies.env"):
    """读取脚本同目录下的 cookies.env（KEY=VALUE 每行一条），方便本地长期保存。"""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), filename)
    data = {}
    if not os.path.exists(path):
        return data
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                key, val = line.split("=", 1)
                data[key.strip().upper()] = val.strip().strip('"').strip("'")
    except OSError:
        pass
    return data


_FILE_COOKIES = _load_cookie_file()

# 优先级：环境变量 > cookies.env 文件（GitHub Actions 上用 Secrets 注入环境变量）
WEIBO_COOKIE = os.environ.get("WEIBO_COOKIE", "").strip() or _FILE_COOKIES.get("WEIBO_COOKIE", "")
SOGOU_COOKIE = os.environ.get("SOGOU_COOKIE", "").strip() or _FILE_COOKIES.get("SOGOU_COOKIE", "")

# 全国性关键词（限定中小学幼儿园语境，含基础教育）
QUERIES = ["幼儿园", "学前教育", "免费学前教育", "安吉游戏", "幼小衔接",
           "保育教育质量评估", "师德师风", "幼儿园教师", "托幼一体化", "家庭教育",
           "义务教育", "基础教育", "课后服务", "幼儿教师"]
# 江苏聚焦关键词
REGION_QUERIES = ["江苏 学前教育", "江苏 幼儿园", "江苏 义务教育", "江苏 基础教育",
                  "南京 幼儿园", "苏州 小学", "江苏 课后服务"]
# 微信公众号检索专用：直接按公众号名/本地词搜，抓到的稿子归到该账号名下
WECHAT_QUERIES = ["扬中教育", "扬中 幼儿园", "扬中 小学"]

REGION_NAME = "江苏"
REGION_RE = re.compile(
    r"江苏|南京|苏州|无锡|常州|南通|徐州|盐城|扬州|泰州|镇江|淮安|连云港|宿迁|"
    r"昆山|张家港|常熟|太仓|江阴|宜兴|丹阳|句容|溧阳|邳州|新沂|沭阳|泗阳|"
    r"东台|兴化|靖江|泰兴|如皋|海门|启东"
)

# ---- 学段过滤：只保留基础教育（幼儿园与义务教育） ----
# 必须命中其一才收录
STAGE_INCLUDE = re.compile(
    r"幼儿园|学前|幼教|幼小衔接|入园|保教|普惠.{0,4}园|托班|托幼|"
    r"义务教育|基础教育|中小学|小学|初中|小升初|双减|课后服务|控辍|随迁子女"
)
# 命中以下词的一般丢弃；但若同时命中「核心学段词」则保留
# （如“中小学幼儿园护学岗”保留，“高校招生”丢弃）
STAGE_EXCLUDE = re.compile(
    r"高校|大学|学院|高职|职业院校|中职|中专|技校|高中|"
    r"高考|考研|研究生|博士|硕士|成人教育|自考|留学|雅思|托福|国际学校|"
    r"老年大学|继续教育|党校|公务员|考公|四六级|电竞"
)
STAGE_CORE = re.compile(
    r"幼儿园|学前|幼教|幼小衔接|义务教育|基础教育|中小学|小学|初中|双减|课后服务"
)

# 地市教育局官网常见的非新闻条目（招标、招聘、公示等），一律丢弃
NOISE_RE = re.compile(r"招标|中标|采购|询价|招聘|招考|面试|体检|公示|名单|成绩查询|"
                      r"竞争性磋商|废标|流标|成交公告|结果公告|信访|值班表|"
                      r"评议结果|获奖结果|批复|拟招生|年检结论")

STATIC_FEEDS = [
    ("新华网·教育", "http://rss.xinhuanet.com/rss/edu.xml"),
    ("中新网·国内", "http://www.chinanews.com/rss/china.xml"),
]

LOCAL_SOURCES = [
    {
        "name": "江苏省教育厅",
        "url": "https://jyt.jiangsu.gov.cn/",
        "base": "https://jyt.jiangsu.gov.cn",
        "link_re": r"/art/\d{4}/\d{1,2}/\d{1,2}/[^\"']+?\.html",
        "max": 30,
        "local": True,
    },
    {
        # 省厅政策文件库：通知、意见、办法原文，是“政策解读”的另一半
        "name": "江苏省教育厅·政策文件",
        "url": "https://jyt.jiangsu.gov.cn/col/col58320/index.html",
        "base": "https://jyt.jiangsu.gov.cn",
        "link_re": r"/art/\d{4}/\d{1,2}/\d{1,2}/[^\"']+?\.html",
        "max": 10,
        "local": True,
        "meta": True,
    },
    {
        "name": "江苏教育新闻网",
        "url": "https://www.jsenews.com/",
        "base": "https://www.jsenews.com",
        "link_re": r"/news/[^\"']+?\.shtml",
        "max": 30,
        "local": True,
    },
    {
        "name": "南京教育",
        "url": "http://edu.nanjing.gov.cn/",
        "base": "http://edu.nanjing.gov.cn",
        "link_re": r"/xwdt/[a-z]+/\d{6}/t\d{8}_\d+\.html",
        "max": 12,
        "assume_basic": True,
        "local": True,
    },
    {
        "name": "扬中教育",
        "url": "http://edu.yz.gov.cn/allStation/yzedu/www_yzedu_net/index.php",
        "base": "http://edu.yz.gov.cn",
        "link_re": r"/allStation/yzedu/www_yzedu_net/article\?id=\d+",
        "max": 8,
        # 链接不带日期，需要进正文页取发布时间
        "meta": True,
        "assume_basic": True,
        "local": True,
    },
    {
        # 扬中教育信息网的“全部资讯”列表：一页 20 条，日期就写在链接后面的 time 标签里
        "name": "扬中教育·资讯",
        "url": "http://edu.yz.gov.cn/allStation/yzedu/www_yzedu_net/news",
        "base": "http://edu.yz.gov.cn",
        "link_re": r"/allStation/yzedu/www_yzedu_net/article\?id=\d+",
        "max": 20,
        "date_nearby": True,
        "assume_basic": True,
        "local": True,
    },
    {
        "name": "镇江教育",
        "url": "https://jyj.zhenjiang.gov.cn/",
        "base": "https://jyj.zhenjiang.gov.cn",
        "link_re": r"/jyj/[a-z]+/\d{6}/[0-9a-f]{20,}\.shtml",
        "max": 8,
        "meta": True,
        "assume_basic": True,
        "local": True,
    },
    {
        "name": "泰州教育",
        "url": "http://jyj.taizhou.gov.cn/",
        "base": "http://jyj.taizhou.gov.cn",
        "link_re": r"/xwzx/[a-z]+/art/\d{4}/art_[0-9a-f]+\.html",
        "max": 8,
        "meta": True,
        "assume_basic": True,
        "local": True,
    },
    {
        "name": "淮安教育",
        "url": "http://jyj.huaian.gov.cn/",
        "base": "http://jyj.huaian.gov.cn",
        "link_re": r"/jyxw/[a-z]+/content/\d+/[0-9a-zA-Z]+\.html",
        "max": 8,
        "meta": True,
        "assume_basic": True,
        "local": True,
    },
    {
        "name": "连云港教育",
        "url": "http://jyj.lyg.gov.cn/",
        "base": "http://jyj.lyg.gov.cn",
        "link_re": r"/lygsjyj/[a-z]+/content/[0-9a-f\-]+\.html",
        "max": 8,
        "meta": True,
        "assume_basic": True,
        "local": True,
    },
    {
        "name": "宿迁教育",
        "url": "http://jyj.suqian.gov.cn/",
        "base": "http://jyj.suqian.gov.cn",
        "link_re": r"/sjyj/[a-z]+/\d{6}/[0-9a-f]{20,}\.shtml",
        "max": 8,
        "meta": True,
        "assume_basic": True,
        "local": True,
    },
    {
        "name": "上海教育",
        "url": "https://edu.sh.gov.cn/",
        "base": "https://edu.sh.gov.cn",
        "link_re": r"/xwzx_[a-z]+/\d{8}/[0-9a-f]{20,}\.html",
        "max": 10,
        "assume_basic": True,
    },
    {
        "name": "宁波教育",
        "url": "http://jyj.ningbo.gov.cn/",
        "base": "http://jyj.ningbo.gov.cn",
        "link_re": r"/col/col\d+/art/\d{4}/art_[0-9a-f]+\.html",
        "max": 6,
        "meta": True,
        "assume_basic": True,
    },
    {
        "name": "嘉兴教育",
        "url": "https://jyj.jiaxing.gov.cn/",
        "base": "https://jyj.jiaxing.gov.cn",
        "link_re": r"/col/col\d+/art/\d{4}/art_[0-9a-f]+\.html",
        "max": 6,
        "meta": True,
        "assume_basic": True,
    },
    {
        "name": "绍兴教育",
        "url": "https://jyj.sx.gov.cn/",
        "base": "https://jyj.sx.gov.cn",
        "link_re": r"/col/col\d+/art/\d{4}/art_[0-9a-f]+\.html",
        "max": 6,
        "meta": True,
        "assume_basic": True,
    },
    {
        "name": "金华教育",
        "url": "http://jyj.jinhua.gov.cn/",
        "base": "http://jyj.jinhua.gov.cn",
        "link_re": r"/col/col\d+/art/\d{4}/art_[0-9a-f]+\.html",
        "max": 6,
        "meta": True,
        "assume_basic": True,
    },
    {
        "name": "台州教育",
        "url": "https://jyj.zjtz.gov.cn/",
        "base": "https://jyj.zjtz.gov.cn",
        "link_re": r"/col/col\d+/art/\d{4}/art_[0-9a-f]+\.html",
        "max": 6,
        "meta": True,
        "assume_basic": True,
    },
]

# 全国性兜底源：教育部列表页是静态 HTML，不依赖搜索引擎接口，
# 在百度/必应/Google 都不可用时仍能保证有内容。
NATIONAL_SOURCES = [
    {
        "name": "教育部·基础教育",
        "url": "http://www.moe.gov.cn/jyb_xwfb/s5148/",
        "base": "http://www.moe.gov.cn/jyb_xwfb/s5148/",
        "max": 16,
        "link_re": r"t\d{8}_\d+\.html",
    },
    {
        "name": "教育部·教育要闻",
        "url": "http://www.moe.gov.cn/jyb_xwfb/s5147/",
        "base": "http://www.moe.gov.cn/jyb_xwfb/s5147/",
        "link_re": r"t\d{8}_\d+\.html",
    },
    {
        # 政策解读：以“负责人答记者问”“政策问答”为主，是政策和落地之间那层解释
        "name": "教育部·政策解读",
        "url": "http://www.moe.gov.cn/jyb_xwfb/s271/",
        "base": "http://www.moe.gov.cn/jyb_xwfb/s271/",
        "link_re": r"t\d{8}_\d+\.html",
        "max": 8,
    },
    {
        # 政策文件原文：和上面的解读成对出现，读解读时能顺手看到原文
        "name": "教育部·政策文件",
        "url": "http://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/",
        "base": "http://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/",
        "link_re": r"t\d{8}_\d+\.html",
        "max": 10,
    },
    {
        "name": "中国教育新闻网",
        "url": "http://www.jyb.cn/",
        "base": "http://www.jyb.cn",
        "link_re": r"t\d{8}_\d+\.html",
        "max": 20,
        "cn_only": True,
    },
    {
        # 中国教育报旗下的学前教育频道
        "name": "中教网·学前教育",
        "url": "http://www.jyb.cn/rmtlistxqjy/",
        "base": "http://www.jyb.cn",
        "link_re": r"t\d{8}_\d+\.html",
        "max": 15,
        "cn_only": True,
    },
    {
        # 中国教育报旗下的基础教育频道
        "name": "中教网·基础教育",
        "url": "http://www.jyb.cn/rmtlistjcjy/",
        "base": "http://www.jyb.cn",
        "link_re": r"t\d{8}_\d+\.html",
        "max": 20,
        "cn_only": True,
    },
    {
        "name": "江苏教育新闻网·要闻",
        "url": "https://www.jsenews.com/news/yw/",
        "base": "https://www.jsenews.com/news/yw/",
        "link_re": r"/news/yw/[^\"']+?\.shtml",
        "max": 20,
        "local": True,
    },
    {
        "name": "江苏教育新闻网·校园",
        "url": "https://www.jsenews.com/news/xy/",
        "base": "https://www.jsenews.com/news/xy/",
        "link_re": r"\.shtml",
        "max": 15,
        "local": True,
    },
    {
        "name": "人民网·教育",
        "url": "http://edu.people.com.cn/",
        "base": "http://edu.people.com.cn",
        "link_re": r"/n\d/\d{4}/\d{4}/c\d+-\d+\.html",
        "max": 8,
    },
    {
        "name": "央视网·教育",
        "url": "https://edu.cctv.com/",
        "base": "https://edu.cctv.com",
        "link_re": r"/\d{4}/\d{2}/\d{2}/ARTI[A-Za-z0-9]+\.shtml",
        "max": 8,
    },
    {
        "name": "中新网·教育",
        "url": "https://www.chinanews.com.cn/edu/",
        "base": "https://www.chinanews.com.cn",
        "link_re": r"/edu/\d{4}/\d{2}-\d{2}/\d+\.shtml",
        "max": 8,
    },
    {
        "name": "中国网·教育",
        "url": "http://edu.china.com.cn/",
        "base": "http://edu.china.com.cn",
        "link_re": r"/20\d{2}-\d{2}/\d{2}/content_\d+\.s?html",
        "max": 10,
    },
    {
        "name": "央广网·教育",
        "url": "https://www.cnr.cn/jy/",
        "base": "https://www.cnr.cn",
        "link_re": r"/jy/(?:[a-z]+/)*\d{8}/t\d{8}_\d+\.shtml",
        "max": 10,
        "soft_stage": True,   # 标题常不写学段，先抓正文再按正文判断
    },
    {
        "name": "中国教育在线",
        "url": "https://news.eol.cn/",
        "base": "https://news.eol.cn",
        "link_re": r"/[a-z]+/\d{6}/t\d{8}_\d+\.shtml",
        "max": 12,
        "soft_stage": True,
    },
    {
        "name": "新浪·教育",
        "url": "https://edu.sina.com.cn/",
        "base": "https://edu.sina.com.cn",
        "link_re": r"edu\.sina\.com\.cn/[a-z]+/20\d{2}-\d{2}-\d{2}/doc-[a-z0-9]+\.shtml",
        "max": 8,
    },
    {
        "name": "北京市教委",
        "url": "https://jw.beijing.gov.cn/",
        "base": "https://jw.beijing.gov.cn/",
        "link_re": r"/(?:tzgg|xxgk)/\d{6}/t\d{8}_\d+\.html",
        "max": 6,
    },
    {
        "name": "上海市教委",
        "url": "https://edu.sh.gov.cn/",
        "base": "https://edu.sh.gov.cn",
        "link_re": r"/xwzx_tpxw/\d{8}/[0-9a-f]{20,}\.html",
        "max": 6,
    },
    {
        "name": "浙江省教育厅",
        "url": "http://jyt.zj.gov.cn/",
        "base": "http://jyt.zj.gov.cn",
        "link_re": r"/art/\d{4}/\d{1,2}/\d{1,2}/art_\d+_\d+\.html",
        "max": 6,
    },
    {
        "name": "广东省教育厅",
        "url": "https://edu.gd.gov.cn/",
        "base": "https://edu.gd.gov.cn",
        "link_re": r"/(?:gdjyxw|zcjd|gsgg)/content/post_\d+\.html",
        "max": 6,
    },
    {
        "name": "南京市教育局",
        "url": "https://edu.nanjing.gov.cn/",
        "base": "https://edu.nanjing.gov.cn",
        "link_re": r"/(?:xwdt/yw|gg)/\d{6}/t\d{8}_\d+\.html",
        "max": 6,
        "local": True,
    },
    {
        "name": "扬州市教育局",
        "url": "http://jyj.yangzhou.gov.cn/",
        "base": "http://jyj.yangzhou.gov.cn",
        "link_re": r"/ybxwj/art/\d{4}/art_\d+\.htm",
        "max": 6,
        "local": True,
    },
    {
        "name": "南通市教育局",
        "url": "http://jyj.nantong.gov.cn/",
        "base": "http://jyj.nantong.gov.cn",
        "link_re": r"/ntsjyj/[a-z]+/content/[0-9a-f\-]{36}\.html",
        "max": 6,
        "local": True,
    },
    {
        "name": "徐州市教育局",
        "url": "http://jyj.xz.gov.cn/",
        "base": "http://jyj.xz.gov.cn",
        "link_re": r"/xwzx/\d{6}/\d{8}/[0-9a-f\-]{36}\.html",
        "max": 6,
        "local": True,
    },
]

def _flag(name, default="1"):
    """环境变量开关：设成 0/false/off 即关闭，不设则按默认值。"""
    return os.environ.get(name, default).strip().lower() not in ("0", "false", "off", "no")


# 国内网络下 Google 新闻不可达（每个关键词要白等几十秒），本地跑可设 USE_GOOGLE_NEWS=0；
# 必应新闻的 format=RSS 接口已失效（返回的是网页），默认关闭。GitHub Actions 上可自行打开。
USE_GOOGLE_NEWS = _flag("USE_GOOGLE_NEWS")
USE_BING_NEWS = _flag("USE_BING_NEWS", "0")
USE_BAIDU_NEWS = _flag("USE_BAIDU_NEWS")
USE_WEIBO = _flag("USE_WEIBO", "0")   # 微博通道可用但易限流、信噪比低，默认关闭；USE_WEIBO=1 打开
USE_WECHAT = _flag("USE_WECHAT")          # 搜狗微信，反爬较强，失败自动跳过
USE_LOCAL_SOURCES = _flag("USE_LOCAL_SOURCES")
USE_NATIONAL_SOURCES = _flag("USE_NATIONAL_SOURCES")   # 教育部列表页兜底源
USE_WEIBO_BROWSER = _flag("USE_WEIBO_BROWSER")         # 用真实浏览器内核请求微博（绕过访客校验）

# 分类规则（从上到下，命中即停）；托育/托班并入学前教育，基础教育归入义务教育
CATEGORY_RULES = [
    ("学前教育", r"学前教育|幼儿园|幼教|幼小衔接|入园|保教|学前儿童|普惠.{0,4}园|托班|托幼|托育|"
                 r"自主游戏|安吉游戏|区域活动|环境创设|去小学化"),
    ("义务教育", r"义务教育|基础教育|中小学|小学|初中|小升初|双减|课后服务|控辍|随迁子女|均衡"),
    ("教师发展", r"教师|师资|教研|园长|校长|培训|职称|师范|资格证|师德|"
                 r"观察记录|学习故事|名师工作室"),
    ("家庭教育", r"家长|亲子|家庭教育|育儿|开放日|家园共育"),
    ("教育政策", r"政策|条例|意见|通知|办法|教育部|教育厅|财政|补贴|免费|规划|督导|法规|质量评估"),
]
CATEGORY_ORDER = {"学前教育": 0, "义务教育": 1, "教育政策": 2, "教师发展": 3, "家庭教育": 4}
CATEGORY_META = {
    "学前教育": ("幼儿园、学前儿童家庭、学前教育管理者", "了解当日学前教育政策与一线动态"),
    "义务教育": ("中小学、义务教育阶段教师与家庭", "了解基础教育改革发展动态"),
    "教育政策": ("教育管理部门、学校与幼儿园、关注政策的家庭", "了解教育政策发布与落地情况"),
    "教师发展": ("幼儿教师、中小学教师、教研机构", "了解教师队伍与教研培训动态"),
    "家庭教育": ("幼儿及中小学生家庭、家长、家庭教育指导机构", "了解家庭教育指导与家校共育动态"),
}

_SSL_CTX = ssl.create_default_context()


# ==================== 工具函数 ====================

def http_get(url, headers=None, timeout=15, retries=2):
    """GET 请求，返回 (文本, 最终URL)。失败抛异常，由调用方容错。"""
    req = urllib.request.Request(url, headers=headers or {
        "User-Agent": UA,
        "Accept": "application/rss+xml, application/xml, text/xml, */*",
    })
    last_err = None
    for i in range(retries + 1):
        try:
            with urllib.request.urlopen(req, timeout=timeout, context=_SSL_CTX) as resp:
                raw = resp.read()
                charset = resp.headers.get_content_charset()
                if charset:
                    text = raw.decode(charset, "replace")
                else:
                    text = None
                    for enc in ("utf-8", "gb18030"):
                        try:
                            text = raw.decode(enc)
                            break
                        except UnicodeDecodeError:
                            continue
                    if text is None:
                        text = raw.decode("utf-8", "replace")
                # 有些站点（如央广网）声明 GBK 但响应头不带 charset，解出来全是乱码
                if text.count("\ufffd") > 8:
                    try:
                        text = raw.decode("gb18030")
                    except UnicodeDecodeError:
                        pass
                return text, resp.geturl()
        except Exception as e:  # noqa: BLE001
            last_err = e
            time.sleep(1.2 * (i + 1))
    raise last_err


def clean_text(s):
    s = re.sub(r"<[^>]+>", " ", s or "")
    s = html.unescape(s)
    return re.sub(r"\s+", " ", s).strip()


def clip(s, n):
    s = (s or "").strip()
    return s if len(s) <= n else s[:n].rstrip("，,、；;。：: ") + "…"


def norm_title(t):
    return re.sub(r"[\s\u3000,，。.:：;；!！?？\"“”'‘’（）()]", "", t or "")


def stable_id(*parts):
    return "r" + hashlib.md5("|".join(parts).encode("utf-8")).hexdigest()[:10]


def parse_date(s, run_dt=None):
    """解析各种时间写法 -> 北京时间 datetime；解析不出返回 None。"""
    s = (s or "").strip()
    if not s:
        return None
    if run_dt is not None:
        if s in ("刚刚", "刚才"):
            return run_dt
        m = re.match(r"(\d+)\s*分钟前", s)
        if m:
            return run_dt - timedelta(minutes=int(m.group(1)))
        m = re.match(r"(\d+)\s*小时前", s)
        if m:
            return run_dt - timedelta(hours=int(m.group(1)))
        m = re.match(r"(\d+)\s*天前", s)
        if m:
            return run_dt - timedelta(days=int(m.group(1)))
        m = re.match(r"今天\s*(\d{1,2}):(\d{2})", s)
        if m:
            return run_dt.replace(hour=int(m.group(1)), minute=int(m.group(2)),
                                  second=0, microsecond=0)
        m = re.match(r"(\d{1,2})月(\d{1,2})日(?:\s*(\d{1,2}):(\d{2}))?", s)
        if m:
            try:
                return datetime(run_dt.year, int(m.group(1)), int(m.group(2)),
                                int(m.group(3) or 0), int(m.group(4) or 0), tzinfo=BJT)
            except ValueError:
                pass
    try:
        dt = parsedate_to_datetime(s)          # RSS 标准 RFC822
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(BJT)
    except Exception:
        pass
    m = re.search(r"(\d{4})[-/年.](\d{1,2})[-/月.](\d{1,2})[日号]?"
                  r"(?:\s+(\d{1,2}):(\d{2}))?", s)
    if m:
        try:
            return datetime(int(m.group(1)), int(m.group(2)), int(m.group(3)),
                            int(m.group(4) or 0), int(m.group(5) or 0), tzinfo=BJT)
        except ValueError:
            return None
    m = re.search(r"(?<!\d)(20\d{2})(\d{2})(\d{2})(?!\d)", s)   # 20260413 形式
    if m:
        try:
            return datetime(int(m.group(1)), int(m.group(2)), int(m.group(3)), tzinfo=BJT)
        except ValueError:
            return None
    return None


def stage_ok(title, desc):
    """学段过滤：只保留基础教育（幼儿园与义务教育阶段）内容。"""
    blob = title + " " + clean_text(desc)
    if not STAGE_INCLUDE.search(blob):
        return False
    if STAGE_EXCLUDE.search(blob) and not STAGE_CORE.search(blob):
        return False
    return True


def classify(title, desc):
    blob = title + " " + clean_text(desc)
    # 解读类稿件优先归到“教育政策”：答记者问、政策问答、发布会实录讲的都是政策本身
    if re.search(r"答记者问|政策解读|解读[:：]|政策问答|新闻发布会|文字实录|负责人就", blob):
        return "教育政策"
    for cat, pattern in CATEGORY_RULES:
        if re.search(pattern, blob):
            return cat
    return None


def make_points(desc):
    plain = clean_text(desc)
    parts = [p.strip() for p in re.split(r"[。！？；]", plain) if len(p.strip()) >= 8]
    pts = [clip(p, 90) for p in parts[:4]]
    return pts or ["本条为简讯，点击「查看原文」阅读完整报道。"]


def parse_feed(xml_text):
    """解析 RSS 2.0 / Atom，返回 [{title, link, pub, desc, img}]。"""
    try:
        root = ET.fromstring(xml_text)
    except ET.ParseError:
        return []
    out = []
    for node in root.iter():
        if node.tag.rsplit("}", 1)[-1].lower() not in ("item", "entry"):
            continue
        rec = {"title": "", "link": "", "pub": "", "desc": "", "img": ""}
        for child in list(node):
            name = child.tag.rsplit("}", 1)[-1].lower()
            text = (child.text or "").strip()
            if name == "title" and not rec["title"]:
                rec["title"] = text
            elif name == "link":
                href = (child.get("href") or "").strip()
                if not rec["link"]:
                    rec["link"] = text or href
            elif name in ("pubdate", "published", "updated", "date") and not rec["pub"]:
                rec["pub"] = text
            elif name in ("description", "summary", "content") and not rec["desc"]:
                rec["desc"] = text
            elif name in ("content", "thumbnail", "enclosure"):
                u = (child.get("url") or "").strip()
                if u and re.search(r"\.(jpg|jpeg|png|webp)(\?|$)", u, re.I) and not rec["img"]:
                    rec["img"] = u
        if not rec["img"]:
            m = re.search(r'<img[^>]+src="([^"]+)"', rec["desc"])
            if m:
                rec["img"] = m.group(1)
        if rec["title"]:
            out.append(rec)
    return out


# ==================== 各源抓取 ====================

def fetch_static_and_rss():
    """固定 RSS 源 + Google/必应新闻关键词检索。"""
    raw, stats = [], []
    feeds = list(STATIC_FEEDS)
    for q in QUERIES + REGION_QUERIES:
        if USE_GOOGLE_NEWS:
            feeds.append(("Google News·" + q,
                          "https://news.google.com/rss/search?q=%s&hl=zh-CN&gl=CN&ceid=CN:zh-Hans"
                          % urllib.parse.quote(q)))
        if USE_BING_NEWS:
            feeds.append(("必应新闻·" + q,
                          "https://www.bing.com/news/search?q=%s&format=RSS"
                          % urllib.parse.quote(q)))
    for name, url in feeds:
        try:
            text, _ = http_get(url)
            recs = parse_feed(text)
            for r in recs:
                r["feed"] = name
            raw.extend(recs)
            stats.append("  [OK] %-24s %3d 条" % (name, len(recs)))
        except Exception as e:  # noqa: BLE001
            stats.append("  [--] %-24s 失败：%s" % (name, type(e).__name__))
        time.sleep(CRAWL_INTERVAL)
    return raw, stats


def fetch_baidu_news():
    """百度资讯搜索，HTML 解析，跳转链接自动还原真实地址。"""
    raw, stats = [], []
    if not USE_BAIDU_NEWS:
        return raw, stats
    queries = QUERIES[:4] + REGION_QUERIES[:3]
    for q in queries:
        got = 0
        for pn in (0, 10):
            url = ("https://www.baidu.com/s?tn=news&word=%s&pn=%d&rn=10&ie=utf-8"
                   % (urllib.parse.quote(q), pn))
            try:
                page, _ = http_get(url, headers={
                    "User-Agent": UA,
                    "Referer": "https://news.baidu.com/",
                    "Accept": "text/html,application/xhtml+xml",
                })
            except Exception:
                break
            for m in re.finditer(
                    r'<h3[^>]*>\s*<a[^>]+href="([^"]+)"[^>]*>(.*?)</a>', page, re.S):
                link, title = m.group(1), clean_text(m.group(2))
                if not title:
                    continue
                tail = page[m.end(): m.end() + 1200]
                src_m = re.search(r'>([^<]{2,24})</a>\s*(?:<[^>]+>\s*)*'
                                  r'(\d{4}年\d{1,2}月\d{1,2}日|\d{4}-\d{2}-\d{2}|'
                                  r'\d+\s*[小时天]前|\d+\s*分钟前|今天\s*\d{1,2}:\d{2})', tail)
                src = src_m.group(1).strip() if src_m else "百度资讯"
                pub = src_m.group(2) if src_m else ""
                if link.startswith("/link?") or "baidu.com/link" in link:
                    if link.startswith("/"):
                        link = "https://www.baidu.com" + link
                    try:
                        _, final = http_get(link, headers={"User-Agent": UA}, retries=0)
                        link = final
                    except Exception:
                        pass
                if not link.startswith("http"):
                    continue
                raw.append({"title": title, "link": link, "pub": pub,
                            "desc": "", "img": "", "feed": "百度资讯·" + src})
                got += 1
            time.sleep(CRAWL_INTERVAL)
        stats.append("  [OK] %-24s %3d 条" % ("百度资讯·" + q, got))
    return raw, stats


def _iter_mblogs(node):
    """递归找出微博接口返回里所有 mblog 对象。"""
    if isinstance(node, dict):
        mb = node.get("mblog")
        if isinstance(mb, dict) and mb.get("text"):
            yield mb
        for v in node.values():
            yield from _iter_mblogs(v)
    elif isinstance(node, list):
        for v in node:
            yield from _iter_mblogs(v)


_WEIBO_BROWSER = None
_WEIBO_BROWSER_DEAD = False  # 初始化失败后不再重试

atexit.register(lambda: _close_weibo_browser())


def _weibo_browser_get_json(url):
    """用真实浏览器内核请求微博接口。

    微博对非浏览器请求一律返回 432 或 Sina Visitor System 页面（跟是否填写 Cookie 无关，
    必须由页面 JS 完成访客握手才会写入 httpOnly 的 SUB Cookie）。这里借 playwright 启动
    本机已有浏览器（Edge / Chrome），或 playwright 自带 Chromium，拿真实上下文再 fetch。
    任何环节不可用都返回 None，由调用方回退到普通 HTTP 请求。"""
    global _WEIBO_BROWSER, _WEIBO_BROWSER_DEAD
    if _WEIBO_BROWSER_DEAD:
        return None
    try:
        if _WEIBO_BROWSER is None:
            from playwright.sync_api import sync_playwright
            pw = sync_playwright().start()
            browser = None
            for kwargs in ({"channel": "msedge"}, {"channel": "chrome"}, {}):
                try:
                    browser = pw.chromium.launch(headless=True, **kwargs)
                    break
                except Exception:
                    continue
            if browser is None:
                raise RuntimeError("no usable browser")
            ctx = browser.new_context(locale="zh-CN", user_agent=UA)
            page = ctx.new_page()
            page.goto("https://m.weibo.cn/", timeout=45000, wait_until="domcontentloaded")
            page.wait_for_timeout(2000)   # 等页面 JS 完成访客握手
            _WEIBO_BROWSER = (pw, browser, page)
        page = _WEIBO_BROWSER[2]
        for _attempt in range(2):
            res = page.evaluate(
                "async (u) => { const r = await fetch(u, {headers: {'X-Requested-With': 'XMLHttpRequest'}});"
                " const t = await r.text(); return {status: r.status, body: t}; }", url)
            if res and res.get("status") == 200:
                try:
                    data = json.loads(res["body"])
                except Exception:
                    data = None
                if data and data.get("ok") == 1:
                    return data
            # 被限流时重新进入首页、重做一次访客握手再试
            page.goto("https://m.weibo.cn/", timeout=45000, wait_until="domcontentloaded")
            page.wait_for_timeout(3000)
    except Exception:
        _WEIBO_BROWSER_DEAD = True
        _close_weibo_browser()
    return None


def _close_weibo_browser():
    global _WEIBO_BROWSER
    if _WEIBO_BROWSER:
        try:
            _WEIBO_BROWSER[1].close()
        except Exception:
            pass
        try:
            _WEIBO_BROWSER[0].stop()
        except Exception:
            pass
        _WEIBO_BROWSER = None


WEIBO_PER_QUERY = 6   # 每个关键词最多留几条，避免微博挤掉官方来源

WEIBO_POLICY_RE = re.compile(
    r"(教育部|教育厅|教育局|政策|通知|意见|方案|规定|条例|办法|规划|部署|改革|督导|"
    r"双减|普惠|学位|招生|编制|经费|财政|补助|免费|课后服务|托育|幼小衔接|"
    r"学前教育|义务教育|开学|停课|复课|安全|检查|评估|标准|会议|发布会|通报|"
    r"调研|启动|落地|施行|出台|印发|现场|举行|开展)")


def _weibo_keep(mb, title):
    """微博信噪比很低：只留开头就带明确政策/机构信号的条目（家长随笔、大V碎碎念一律丢弃）。"""
    if not title or len(title) < 16:
        return False
    return bool(WEIBO_POLICY_RE.search(title[:45]))


def fetch_weibo():
    """微博搜索（m 站 container 接口）。仅取标题/摘要/链接等元数据，并经质量过滤。"""
    raw, stats = [], []
    if not USE_WEIBO:
        return raw, stats
    queries = QUERIES[:3] + REGION_QUERIES[:3]
    for q in queries:
        got = 0
        cid = "100103type=1&q=" + q
        url = ("https://m.weibo.cn/api/container/getIndex?containerid=%s"
               "&page_type=searchall&page=1"
               % urllib.parse.quote(cid, safe=""))
        headers = {
            "User-Agent": ("Mozilla/5.0 (iPhone; CPU iPhone OS 16_0 like Mac OS X) "
                           "AppleWebKit/605.1.15 Mobile/15E148 Safari/604.1"),
            "Referer": "https://m.weibo.cn/",
            "Accept": "application/json, text/plain, */*",
            "X-Requested-With": "XMLHttpRequest",
        }
        if WEIBO_COOKIE:
            headers["Cookie"] = WEIBO_COOKIE
        data = None
        via = ""
        if USE_WEIBO_BROWSER:
            data = _weibo_browser_get_json(url)
            if data and data.get("ok") == 1:
                via = "（浏览器）"
            else:
                data = None
        if data is None:
            try:
                text, _ = http_get(url, headers=headers)
                data = json.loads(text)
                if data.get("ok") != 1:
                    raise ValueError("not ok")
            except Exception:
                stats.append("  [--] %-24s 失败（接口不可用或需登录态）" % ("微博·" + q))
                time.sleep(CRAWL_INTERVAL)
                continue
        for mb in _iter_mblogs(data):
            title = clean_text(mb.get("text"))
            if not _weibo_keep(mb, title):
                continue
            link = mb.get("scheme") or ("https://m.weibo.cn/detail/" + str(mb.get("id", "")))
            user = (mb.get("user") or {}).get("screen_name", "")
            raw.append({
                "title": clip(title, 60),
                "link": link,
                "pub": mb.get("created_at", ""),
                "desc": title,
                "img": "",
                "feed": "微博·" + (user or q),
            })
            got += 1
            if got >= WEIBO_PER_QUERY:
                break
        stats.append("  [OK] %-24s %3d 条%s" % ("微博·" + q, got, via))
        time.sleep(1.5)
    return raw, stats


def _resolve_sogou_link(href):
    """搜狗微信 /link?url= 跳转还原为 mp.weixin.qq.com 真实地址。"""
    if href.startswith("/"):
        href = "https://weixin.sogou.com" + href
    try:
        page, final = http_get(href,
                               headers={"User-Agent": UA,
                                        "Referer": "https://weixin.sogou.com/"},
                               retries=0)
    except Exception:
        return href
    if "mp.weixin.qq.com" in final:
        return final
    m = (re.search(r'window\.location\.replace$$"([^"]+)"$$', page) or
         re.search(r"var url = '([^']+)'", page) or
         re.search(r"URL = '([^']+)'", page))
    if m:
        return html.unescape(m.group(1))
    return href


def fetch_wechat():
    """微信公众号文章（经搜狗微信检索）。反爬较强，失败自动跳过。"""
    raw, stats = [], []
    if not USE_WECHAT:
        return raw, stats
    queries = WECHAT_QUERIES + QUERIES[:3] + REGION_QUERIES[:2]
    for q in queries:
        got = 0
        page = ""
        used_type = 2
        for wtype in (2, 1):
            try:
                page, _ = http_get(
                    "https://weixin.sogou.com/weixin?type=%d&query=%s&page=1"
                    % (wtype, urllib.parse.quote(q)),
                    headers={
                        "User-Agent": UA,
                        "Referer": "https://weixin.sogou.com/",
                        "Accept": "text/html,application/xhtml+xml",
                        **({"Cookie": SOGOU_COOKIE} if SOGOU_COOKIE else {}),
                    }, retries=1)
            except Exception:
                page = ""
            if "txt-box" in page or "/link?url=" in page:
                used_type = wtype
                break
        if (not page) or ("验证码" in page) or ("antispider" in page):
            stats.append("  [--] %-24s 失败（反爬拦截，可填 SOGOU_COOKIE 后重试）" % ("微信·" + q))
            time.sleep(CRAWL_INTERVAL)
            continue
        for m in re.finditer(
                r'<a[^>]+href="(/link\?url=[^"]+)"[^>]*>(.*?)</a>', page, re.S):
            title = clean_text(m.group(2))
            if len(title) < 6:
                continue
            tail = page[m.end(): m.end() + 800]
            acct_m = (re.search(r'class="account"[^>]*>([^<]+)<', tail) or
                      re.search(r'>([^<>]{2,20})</a>\s*(?:<[^>]+>\s*)*<span', tail))
            acct = acct_m.group(1).strip() if acct_m else "微信公众号"
            t_m = re.search(r"timeConvert$$'(\d+)'$$", tail) or re.search(r"(\d{4}-\d{2}-\d{2})", tail)
            if t_m and t_m.group(0).startswith("timeConvert"):
                pub = datetime.fromtimestamp(int(t_m.group(1)), BJT).strftime("%Y-%m-%d %H:%M")
            elif t_m:
                pub = t_m.group(1)
            else:
                pub = ""
            raw.append({
                "title": clip(title, 60),
                "link": _resolve_sogou_link(m.group(1)),
                "pub": pub,
                "desc": title,
                "img": "",
                "feed": "微信公众号·" + acct,
            })
            got += 1
            if got >= 8:
                break
        stats.append("  [OK] %-24s %3d 条（type=%d）" % ("微信·" + q, got, used_type))
        time.sleep(CRAWL_INTERVAL)
    return raw, stats


META_DESC_RE = re.compile(r'<meta[^>]+name=["\']description["\'][^>]+content=["\']([^"\']+)', re.I)
OG_IMG_RE = re.compile(r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)', re.I)
PUB_TIME_RE = re.compile(r"(\d{4}-\d{2}-\d{2})[\sT]+(\d{1,2}:\d{2})(?!\d)")
PUB_CTX_RE = re.compile(
    r"(?:发布时间|发布日期|发文日期|时间)[:：\s]*[^0-9]{0,8}(20\d{2})[-年/.](\d{1,2})[-月/.](\d{1,2})日?")
PUB_META_RE = re.compile(
    r'<meta[^>]+(?:property|name)=["\'](?:article:published_time|pubdate|publishdate)["\'][^>]+content=["\']'
    r'(20\d{2})-(\d{1,2})-(\d{1,2})', re.I)


def fetch_article_meta(url):
    """取正文页的摘要、配图与发布时间；失败返回空串，不影响列表页信息。"""
    try:
        page, _ = http_get(url, headers={"User-Agent": UA}, retries=0, timeout=10)
    except Exception:  # noqa: BLE001
        return "", "", ""
    desc = ""
    m = META_DESC_RE.search(page)
    if m:
        desc = clean_text(m.group(1))
    if len(desc) < 30:
        for p in re.findall(r"<p[^>]*>(.*?)</p>", page, re.S | re.I)[:15]:
            t = clean_text(p)
            if 40 <= len(t) <= 400:
                desc = t
                break
    img = ""
    im = OG_IMG_RE.search(page)
    if im and im.group(1).startswith("http"):
        img = im.group(1)
    pub = ""
    pm = PUB_TIME_RE.search(page)
    if pm:
        pub = "%s %s" % (pm.group(1), pm.group(2))
    else:
        for cre in (PUB_META_RE, PUB_CTX_RE):
            cm = cre.search(page)
            if cm:
                pub = "%s-%02d-%02d 00:00" % (cm.group(1), int(cm.group(2)), int(cm.group(3)))
                break
    return clip(desc, 140), img, pub


def date_from_url(url):
    """从文章链接里解析发布日期，列表页常把日期编码在 URL 中。"""
    m = re.search(r"t(20\d{2})(\d{2})(\d{2})_", url)          # t20261215_
    if m:
        return "%s-%s-%s" % m.groups()
    m = re.search(r"/(20\d{2})/(\d{2})(\d{2})/", url)          # /2026/1125/  人民网式
    if m:
        mo, d = int(m.group(2)), int(m.group(3))
        if 1 <= mo <= 12 and 1 <= d <= 31:
            return "%s-%02d-%02d" % (m.group(1), mo, d)
    m = re.search(r"/(20\d{2})[/\-](\d{1,2})[/\-](\d{1,2})/", url)   # /2026/12/15/
    if m:
        return "%04d-%02d-%02d" % (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    m = re.search(r"/(20\d{2})(\d{2})(\d{2})/", url)          # /20261207/
    if m:
        mo, d = int(m.group(2)), int(m.group(3))
        if 1 <= mo <= 12 and 1 <= d <= 31:
            return "%s-%02d-%02d" % (m.group(1), mo, d)
    m = re.search(r"/(20\d{2})(\d{2})/", url)                  # /202612/
    if m:
        return "%s-%s-01" % (m.group(1), m.group(2))
    m = re.search(r"/(20\d{2})/", url)                         # 只到年份
    if m:
        return "%s-01-01" % m.group(1)
    return ""


def fetch_national_sources():
    """教育部栏目列表页（静态），逐条补正文摘要与发布时间。"""
    raw, stats = [], []
    if not USE_NATIONAL_SOURCES:
        return raw, stats
    anchor_re = re.compile(r'<a[^>]+href="([^"]+)"[^>]*>(.*?)</a>', re.S | re.I)
    # 中国教育新闻网/中教网这类站点只有国内网络能连上，
    # 在 GitHub 海外 runner 上必然超时，直接跳过，省下每次十几秒的等待
    overseas = os.environ.get("GITHUB_ACTIONS", "").lower() == "true"
    for src in NATIONAL_SOURCES:
        got = 0
        if src.get("cn_only") and overseas:
            stats.append("  [--] %-24s 跳过（仅国内网络可访问）" % src["name"])
            continue
        try:
            page, _ = http_get(src["url"], headers={"User-Agent": UA})
        except Exception as e:  # noqa: BLE001
            stats.append("  [--] %-24s 失败：%s" % (src["name"], type(e).__name__))
            continue
        seen = set()
        cands = []
        for m in anchor_re.finditer(page):
            href, text = m.group(1), clean_text(m.group(2))
            text = re.sub(r"^[·•\-\|,，、\s]+", "", text)
            if not re.search(src["link_re"], href):
                continue
            pub_hint = ""
            bm = re.search(r"\[(\d{1,2})-(\d{1,2})\]\s*$", text)
            if bm:
                text = text[: bm.start()].strip()
                pub_hint = "%04d-%02d-%02d" % (datetime.now(BJT).year,
                                               int(bm.group(1)), int(bm.group(2)))
            if not (6 <= len(text) <= 60):
                continue
            # 先按标题预筛学段，命中基础教育才去抓正文，省下大量无效请求
            if not src.get("soft_stage") and not stage_ok(text, ""):
                continue
            link = urllib.parse.urljoin(src["base"], href)
            if link in seen:
                continue
            seen.add(link)
            cands.append((date_from_url(link) or pub_hint or "", text, link))
        # 日期新的优先，避免被列表页里的旧专题挤掉名额
        cands.sort(key=lambda c: c[0], reverse=True)
        for _hint, text, link in cands[: src.get("max", 12)]:
            desc, img, meta_pub = fetch_article_meta(link)
            pub_final = meta_pub or date_from_url(link) or _hint or ""
            rec = {"title": text, "link": link, "pub": pub_final,
                   "desc": desc, "img": img, "feed": src["name"]}
            if src.get("local"):
                rec["local_region"] = REGION_NAME
            raw.append(rec)
            got += 1
        stats.append("  [OK] %-24s %3d 条" % (src["name"], got))
        time.sleep(CRAWL_INTERVAL)
    return raw, stats


def fetch_local_sources():
    """江苏本地源列表页解析。"""
    raw, stats = [], []
    if not USE_LOCAL_SOURCES:
        return raw, stats
    anchor_re = re.compile(r'<a[^>]+href="([^"]+)"[^>]*>(.*?)</a>', re.S | re.I)
    for src in LOCAL_SOURCES:
        got = 0
        try:
            page, _ = http_get(src["url"], headers={"User-Agent": UA})
        except Exception as e:  # noqa: BLE001
            stats.append("  [--] %-24s 失败：%s" % (src["name"], type(e).__name__))
            continue
        seen = set()
        for m in anchor_re.finditer(page):
            href, text = m.group(1), clean_text(m.group(2))
            text = re.sub(r"^[·•\-\|,，、\s]+", "", text)
            if not re.search(src["link_re"], href):
                continue
            if not (6 <= len(text) <= 60):
                continue
            link = urllib.parse.urljoin(src["base"], href)
            if link in seen:
                continue
            seen.add(link)
            pub_final = date_from_url(link) or ""
            desc, img = "", ""
            if not pub_final and src.get("date_nearby"):
                # 有些站点把发布日期放在链接后面的 <time datetime="..."> 里，
                # 直接就地取，比逐条进正文页快得多
                tail = page[m.end(): m.end() + 500]
                dm = re.search(r'<time[^>]*datetime="(20\d{2})-(\d{2})-(\d{2})(?:[T ](\d{2}):(\d{2}))?', tail, re.I)
                if dm:
                    hh = dm.group(4) or "00"
                    mm = dm.group(5) or "00"
                    pub_final = "%s-%s-%s %s:%s" % (dm.group(1), dm.group(2), dm.group(3), hh, mm)
            if src.get("meta"):
                # 这类站点链接里没有日期，只能进正文页取发布时间；
                # 取不到就丢弃，否则会被算成“今天”，污染当日归档
                desc, img, meta_pub = fetch_article_meta(link)
                if not meta_pub:
                    continue
                pub_final = meta_pub
            if not pub_final:
                continue   # 没有日期的一律不要，避免被算成“今天”
            rec = {"title": text, "link": link, "pub": pub_final,
                   "desc": desc, "img": img, "feed": src["name"],
                   "assume_basic": src.get("assume_basic", False)}
            if src.get("local"):
                rec["local_region"] = REGION_NAME
            raw.append(rec)
            got += 1
            if got >= src.get("max", 15):
                break
        stats.append("  [OK] %-24s %3d 条" % (src["name"], got))
        time.sleep(CRAWL_INTERVAL)
    return raw, stats


def fetch_all():
    raw, stats = [], []
    for fn in (fetch_static_and_rss, fetch_baidu_news, fetch_weibo,
               fetch_wechat, fetch_local_sources, fetch_national_sources):
        try:
            items, st = fn()
            raw.extend(items)
            stats.extend(st)
        except Exception as e:  # noqa: BLE001
            stats.append("  [--] %-24s 异常：%s" % (fn.__name__, type(e).__name__))
    return raw, stats


# ==================== 整理 ====================

def build_items(raw_items, run_dt):
    seen_link, seen_title, out = set(), set(), []
    dropped_stage = 0
    for r in raw_items:
        title = clean_text(r["title"])
        title = re.sub(r"^[·•\-–—\|,，、:：\s]+", "", title)
        link = (r.get("link") or "").split("#")[0].strip()
        if not title or not link.startswith("http"):
            continue
        if "news.google.com" in link.lower():
            continue  # Google 新闻跳转链在国内打不开，直接丢弃

        source = r.get("feed", "网络来源")
        m = re.search(r"\s[-—–]\s([^—–-]{2,16})$", title)
        if m and source.startswith(("Google News", "必应新闻")):
            source = m.group(1).strip()
            title = title[: m.start()].strip()

        key_title = norm_title(title)
        if link in seen_link or key_title in seen_title:
            continue

        desc_plain = clean_text(r.get("desc", ""))

        if NOISE_RE.search(title):
            continue

        # 学段过滤：非基础教育（幼儿园/义务教育）的内容直接丢弃
        if not stage_ok(title, desc_plain):
            # 地市教育局官网本身以基础教育为主，标题没写学段时按基础教育处理
            if not (r.get("assume_basic") and not STAGE_EXCLUDE.search(title + " " + desc_plain)):
                dropped_stage += 1
                continue

        cat = classify(title, desc_plain)
        if not cat:
            cat = "义务教育" if r.get("assume_basic") else None
        if not cat:
            continue

        region = (r.get("local_region")
                  or (REGION_NAME if REGION_RE.search(title + " " + desc_plain) else ""))
        pub_dt = parse_date(r.get("pub", ""), run_dt) or run_dt
        scope, value = CATEGORY_META[cat]

        seen_link.add(link)
        seen_title.add(key_title)
        out.append({
            "id": stable_id(link),
            "title": clip(title, 60),
            "summary": clip(desc_plain, 110) or "暂无摘要，点击「查看原文」阅读完整报道。",
            "category": cat,
            "source": clip(source, 20),
            "published": pub_dt.strftime("%Y-%m-%d %H:%M"),
            "url": link,
            "region": region,
            "scope": scope,
            "value": value,
            "image": r.get("img", ""),
            "imageAlt": clip(title, 40),
            "points": make_points(desc_plain),
            "_ts": pub_dt.timestamp(),
            "_day": pub_dt.strftime("%Y-%m-%d"),
        })
    return out, dropped_stage


def assemble_day(day_key, items, run_dt, max_per_day):
    items = sorted(items, key=lambda x: (
        CATEGORY_ORDER.get(x["category"], 9),
        0 if x.get("region") == REGION_NAME else 1,
        -x["_ts"]))
    items = items[:max_per_day]
    d = datetime.strptime(day_key, "%Y-%m-%d")
    clean_items = []
    for it in items:
        it = dict(it)
        it.pop("_ts", None)
        it.pop("_day", None)
        clean_items.append(it)
    return {
        "label": d.strftime("%m.%d"),
        "weekday": "周" + WEEK_CN[d.weekday()],
        "full": "%d年%d月%d日" % (d.year, d.month, d.day),
        "fullWeek": "星期" + WEEK_CN[d.weekday()],
        "updated": run_dt.strftime("%Y-%m-%d %H:%M"),
        "items": clean_items,
    }


def merge_days(old_days, new_days, keep_days, run_dt, max_per_day):
    merged = dict(old_days)
    for day_key, day in new_days.items():
        existing = merged.get(day_key, {}).get("items", [])
        seen_ids = {i.get("id") for i in existing}
        seen_titles = {norm_title(i.get("title", "")) for i in existing}
        combined = list(existing)
        for it in day["items"]:
            if it["id"] in seen_ids or norm_title(it["title"]) in seen_titles:
                continue
            seen_ids.add(it["id"])
            seen_titles.add(norm_title(it["title"]))
            combined.append(it)
        combined.sort(key=lambda x: (
            CATEGORY_ORDER.get(x["category"], 9),
            0 if x.get("region") == REGION_NAME else 1,
            -datetime.strptime(x["published"], "%Y-%m-%d %H:%M").timestamp()))
        day = dict(day)
        day["items"] = combined[:max(max_per_day, len(existing))]
        merged[day_key] = day
    cutoff = (run_dt - timedelta(days=keep_days)).strftime("%Y-%m-%d")
    return {k: v for k, v in merged.items() if k >= cutoff}


# ==================== 链接可用性校验 ====================

GOOGLE_REDIRECT_HOSTS = ("news.google.com", "google.com/rss", "googleusercontent.com")

# 额外拉黑的站点：这些域名在部分国内网络下打不开（例如校园网/CERNET 出口被限），
# 用环境变量 BLOCK_HOSTS 覆盖，逗号分隔；设成空字符串即不拉黑任何站点。
BLOCK_HOSTS = tuple(h.strip().lower() for h in
                    os.environ.get("BLOCK_HOSTS", "").split(",") if h.strip())


class _LinkChecker(object):
    """并发探测原文链接是否可打开，结果缓存在实例内，避免重复请求。"""

    def __init__(self, timeout=8, workers=12):
        self.timeout = timeout
        self.workers = workers
        self.cache = {}

    def _one(self, url):
        low = url.lower()
        for bad in GOOGLE_REDIRECT_HOSTS:
            if bad in low:
                return False
        for bad in BLOCK_HOSTS:
            if bad in low:
                return False
        try:
            req = urllib.request.Request(url, headers={
                "User-Agent": UA,
                "Accept": "text/html,application/xhtml+xml,*/*;q=0.8",
                "Accept-Language": "zh-CN,zh;q=0.9",
                "Range": "bytes=0-4096",
            })
            with urllib.request.urlopen(req, timeout=self.timeout) as r:
                return 200 <= getattr(r, "status", 200) < 400
        except urllib.error.HTTPError as e:
            # 部分站点对脚本返回 403/405/429，但浏览器里能正常打开，保留
            return e.code in (401, 403, 405, 406, 429)
        except Exception:  # noqa: BLE001  超时、DNS、SSL、连接重置等一律视为打不开
            return False

    def check(self, urls):
        urls = [u for u in urls if u and u not in self.cache]
        if urls:
            with ThreadPoolExecutor(max_workers=self.workers) as pool:
                futures = {pool.submit(self._one, u): u for u in urls}
                for fut in as_completed(futures):
                    self.cache[futures[fut]] = bool(fut.result())
        return self.cache


def verify_days(days, trusted=None, timeout=12, workers=12):
    """丢掉打不开的原文链接（含 Google 新闻跳转链），并移除因此变空的日期。

    trusted：历史归档里已经收录过的链接。这些链接当初入档时校验过，
    不同出口的网络判断会不一致（海外 runner 打不开国内站），
    再校验一次会把本地抓到的国内稿子误删，所以直接放行。
    """
    trusted = trusted or set()
    urls = sorted({it.get("url") for d in days.values() for it in d.get("items", [])
                   if it.get("url") and it.get("url") not in trusted})
    if not urls:
        print("  -- 链接校验：没有新增链接需要检查")
        return days, 0
    cache = _LinkChecker(timeout=timeout, workers=workers).check(urls)
    if os.environ.get("VERIFY_DEBUG"):
        for u in urls:
            if not cache.get(u):
                print("  [丢弃] %s" % u)
    dropped = 0
    out = {}
    for key, day in days.items():
        keep = [it for it in day.get("items", [])
                if cache.get(it.get("url")) or it.get("url") in trusted]
        dropped += len(day.get("items", [])) - len(keep)
        if keep:
            day = dict(day)
            day["items"] = keep
            out[key] = day
    print("  -- 链接校验：%d 个新链接，丢弃 %d 条打不开的内容" % (len(urls), dropped))
    return out, dropped


# ==================== 输出 ====================

def write_outputs(out_dir, days, run_dt, region_only):
    os.makedirs(out_dir, exist_ok=True)
    payload = {
        "meta": {
            "updated": run_dt.strftime("%Y-%m-%d %H:%M"),
            "keywords": QUERIES + REGION_QUERIES,
            "stages": ["幼儿园", "义务教育"],
            "region_focus": REGION_NAME,
            "region_only": bool(region_only),
            "notice": "仅收录基础教育内容（幼儿园与义务教育阶段）；整理自公开报道（含微博、微信公众号等用户生成内容），以来源原文为准。",
        },
        "days": days,
    }
    json_path = os.path.join(out_dir, "data.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=1)

    js_body = (json.dumps(days, ensure_ascii=False)
               .replace("\u2028", "\\u2028").replace("\u2029", "\\u2029"))
    js_path = os.path.join(out_dir, "data.js")
    with open(js_path, "w", encoding="utf-8") as f:
        f.write("/* 教育今日刊 · 由 crawler.py 自动生成于 %s，请勿手工编辑 */\n"
                % run_dt.strftime("%Y-%m-%d %H:%M"))
        f.write("window.EDU_META = %s;\n" % json.dumps(payload["meta"], ensure_ascii=False))
        f.write("window.EDU_DATA = %s;\n" % js_body)
    return json_path, js_path


# ==================== 主流程 ====================

def main():
    ap = argparse.ArgumentParser(description="教育今日刊 · 自动数据抓取（基础教育 · 江苏聚焦）")
    ap.add_argument("--out-dir", default=".", help="输出目录（默认当前目录）")
    ap.add_argument("--days", type=int, default=30, help="归档保留天数（默认 30）")
    ap.add_argument("--max-per-day", type=int, default=24, help="每天最多条目数（默认 24）")
    ap.add_argument("--region-only", action="store_true", help="只保留江苏相关条目")
    ap.add_argument("--dry-run", action="store_true", help="只打印，不写文件")
    ap.add_argument("--no-verify", action="store_true",
                    help="跳过原文链接可用性校验（默认开启校验，丢掉打不开的链接）")
    args = ap.parse_args()

    run_dt = datetime.now(BJT)
    print("[教育今日刊] 开始抓取 %s ..." % run_dt.strftime("%Y-%m-%d %H:%M"))

    raw_items, stats = fetch_all()
    items, dropped_stage = build_items(raw_items, run_dt)
    print("\n".join(stats))

    js_count = sum(1 for i in items if i["region"] == REGION_NAME)
    print("  -- 学段过滤丢弃 %d 条（高教/职教/高考考研等）" % dropped_stage)
    print("  -- 去重筛选后可用：%d 条（其中江苏 %d 条）" % (len(items), js_count))

    if args.region_only:
        items = [i for i in items if i["region"] == REGION_NAME]
        print("  -- region-only：保留江苏条目 %d 条" % len(items))

    new_days = {}
    for it in items:
        new_days.setdefault(it["_day"], []).append(it)
    new_days = {k: assemble_day(k, v, run_dt, args.max_per_day) for k, v in new_days.items()}

    old_days = {}
    json_path = os.path.join(args.out_dir, "data.json")
    if os.path.exists(json_path):
        try:
            with open(json_path, encoding="utf-8") as f:
                old_days = json.load(f).get("days", {})
        except Exception:
            old_days = {}

    days = merge_days(old_days, new_days, args.days, run_dt, args.max_per_day)

    if not args.no_verify and _flag("VERIFY_LINKS"):
        old_urls = {it.get("url") for d in old_days.values() for it in d.get("items", [])}
        days, _ = verify_days(days, trusted=old_urls)

    for k in sorted(days.keys(), reverse=True):
        n_js = sum(1 for i in days[k]["items"] if i.get("region") == REGION_NAME)
        print("  [归档] %s（%s）：%d 条，江苏 %d 条"
              % (k, days[k]["label"], len(days[k]["items"]), n_js))

    if args.dry_run:
        print("\n[dry-run] 未写入文件。")
        return 0
    if not days:
        print("  [警告] 本次未获取到任何条目，未写入文件。请检查网络或数据源配置。")
        return 1

    jp, jsp = write_outputs(args.out_dir, days, run_dt, args.region_only)
    print("\n已生成：%s / %s" % (jsp, jp))
    return 0


if __name__ == "__main__":
    sys.exit(main())