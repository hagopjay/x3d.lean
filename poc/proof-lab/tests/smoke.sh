#!/usr/bin/env bash
# Build the lab, serve it with a local X_ITE, and run every tab once in headless Chromium.
# Needs python3, node, npm, and playwright-core with a Chromium (npx playwright install chromium).
set -euo pipefail
cd "$(dirname "$0")/.."
W=$(mktemp -d)
python3 -I build.py --local "$W"
(cd "$W" && npm pack -s x_ite@16.9.1 >/dev/null && tar -xzf x_ite-16.9.1.tgz && mv package/dist x_ite)
python3 -m http.server 8765 -d "$W" >/dev/null 2>&1 & S=$!
trap 'kill $S' EXIT
sleep 1
node tests/drive.js '[{"dump":"cascade"},
  {"click":"#t-binding","wait":3000,"dump":"binding"},
  {"click":"#t-time","wait":4000,"dump":"time"},
  {"click":"#t-transform","wait":3000,"dump":"transform"},
  {"click":"#t-brdf","wait":3000,"dump":"brdf"},
  {"click":"#t-schema","wait":6000,"dump":"schema"}]'
