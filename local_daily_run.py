# -*- coding: utf-8 -*-
"""
教育今日刊 · 本机每日抓取与回推
--------------------------------
1. 先从 GitHub 仓库拉最新的 data.json（保证和线上衔接，不会覆盖云端已有内容）
2. 用本机（国内网络）跑 crawler.py，江浙沪地方站基本都能通
3. 条数有增加就把 data.json / data.js 推回仓库，GitHub Pages 自动更新

用法：python local_daily_run.py
日志：logs/YYYY-MM-DD.log
凭证：同目录 push.env 里的 GH_TOKEN=...
"""
import base64
import json
import os
import subprocess
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime

BASE = os.path.dirname(os.path.abspath(__file__))
REPO = "Mr-ChenXH/edu-daily"
BRANCH = "main"
API = "https://api.github.com/repos/%s/contents/" % REPO
PYTHON = sys.executable
LOG_DIR = os.path.join(BASE, "logs")


def log(msg):
    line = "[%s] %s" % (datetime.now().strftime("%Y-%m-%d %H:%M:%S"), msg)
    print(line)
    os.makedirs(LOG_DIR, exist_ok=True)
    with open(os.path.join(LOG_DIR, datetime.now().strftime("%Y-%m-%d") + ".log"),
              "a", encoding="utf-8") as f:
        f.write(line + "\n")


def token():
    t = os.environ.get("GH_TOKEN", "").strip()
    if t:
        return t
    path = os.path.join(BASE, "push.env")
    if os.path.exists(path):
        for raw in open(path, encoding="utf-8"):
            raw = raw.strip()
            if raw.startswith("GH_TOKEN="):
                return raw.split("=", 1)[1].strip()
    return ""


def api(path, method="GET", body=None):
    data = json.dumps(body).encode("utf-8") if body is not None else None
    req = urllib.request.Request(
        API + path, data=data, method=method,
        headers={"Authorization": "token " + token(),
                 "Accept": "application/vnd.github+json",
                 "User-Agent": "edu-daily-local"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def pull(name):
    """取仓库里的文件，写入本地；返回 (本地字节, 远端 sha)。"""
    meta = api(name)
    raw = base64.b64decode(meta["content"])
    with open(os.path.join(BASE, name), "wb") as f:
        f.write(raw)
    return raw, meta["sha"]


def count_items(path):
    try:
        with open(path, encoding="utf-8") as f:
            days = json.load(f).get("days", {})
        return sum(len(d.get("items", [])) for d in days.values()), len(days)
    except Exception:
        return 0, 0


def push(name, data=b"", message=""):
    meta = api(name)                      # 重新取一次 sha，避免期间被 Actions 改过
    body = {"message": message,
            "content": base64.b64encode(data).decode("ascii"),
            "sha": meta["sha"], "branch": BRANCH}
    api(name, "PUT", body)


def main():
    if not token():
        log("错误：没找到 GH_TOKEN（环境变量或 push.env），无法回推")
        return 2

    os.chdir(BASE)
    log_path = os.path.join(LOG_DIR, datetime.now().strftime("%Y-%m-%d") + ".log")
    if os.path.exists(log_path):
        try:
            today_log = open(log_path, encoding="utf-8").read()
        except Exception:  # noqa: BLE001
            today_log = ""
        # 同一天内如果两小时内刚成功跑过就跳过；超过两小时允许再跑一次，
        # 这样早上手动跑过之后，10:20 的定时任务仍能补上当天上午的新稿
        last_done = None
        for line in today_log.splitlines():
            if "===== 完成 =====" in line:
                try:
                    last_done = datetime.strptime(line[1:20], "%Y-%m-%d %H:%M:%S")
                except Exception:  # noqa: BLE001
                    pass
        if last_done and (datetime.now() - last_done).total_seconds() < 7200:
            log("今天 %s 刚跑成功过（两小时内），本次跳过" % last_done.strftime("%H:%M"))
            return 0
    log("===== 开始 =====")

    try:
        pull("data.json")
        log("已拉取云端 data.json")
    except Exception as e:  # noqa: BLE001
        log("拉取云端数据失败（继续用本地旧数据）：%s" % e)

    before, before_days = count_items(os.path.join(BASE, "data.json"))
    log("抓取前：%d 条 / %d 天" % (before, before_days))

    env = dict(os.environ)
    env.update({"USE_GOOGLE_NEWS": "0", "USE_BAIDU_NEWS": "0",
                "USE_WEIBO": "0", "VERIFY_LINKS": "1",
                "BLOCK_HOSTS": "www.jyb.cn",
                "PYTHONIOENCODING": "utf-8"})
    started = time.time()
    proc = subprocess.run([PYTHON, "crawler.py", "--out-dir", "."],
                          cwd=BASE, env=env, capture_output=True)
    out = (proc.stdout or b"").decode("utf-8", "replace")
    for line in out.strip().splitlines():
        log("  " + line)
    if proc.returncode != 0:
        log("crawler.py 退出码 %s，本次不回推" % proc.returncode)
        return 1

    after, after_days = count_items(os.path.join(BASE, "data.json"))
    log("抓取后：%d 条 / %d 天（耗时 %.0f 秒）" % (after, after_days, time.time() - started))
    if after <= before:
        log("没有新增内容，跳过回推")
        return 0

    stamp = datetime.now().strftime("%Y-%m-%d")
    try:
        push("data.json", open(os.path.join(BASE, "data.json"), "rb").read(),
             "data: 本地抓取补充 %s（%d 条）" % (stamp, after))
        push("data.js", open(os.path.join(BASE, "data.js"), "rb").read(),
             "data: 本地抓取补充 %s（%d 条）" % (stamp, after))
        log("已回推仓库，GitHub Pages 将在 1-2 分钟内更新")
    except Exception as e:  # noqa: BLE001
        log("回推失败：%s" % e)
        return 1
    log("===== 完成 =====")
    return 0


if __name__ == "__main__":
    sys.exit(main())