#!/bin/bash
# 双击启动验证码查询台
cd "$(dirname "$0")" || exit 1

PY=""
for c in /Users/qinshimingyue/.workbuddy/binaries/python/envs/default/bin/python \
         /usr/bin/python3 "$(command -v python3)"; do
  if [ -n "$c" ] && [ -x "$c" ]; then PY="$c"; break; fi
done

if [ -z "$PY" ]; then
  echo "没找到 python3。请先安装：xcode-select --install"
  read -r -p "按回车退出..."
  exit 1
fi

"$PY" app.py
echo ""
read -r -p "服务已停止，按回车关闭窗口..."
