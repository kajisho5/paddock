#!/usr/bin/env bash
# 渡したバージョンの1つ前の PADDOCK GATE の配布 zip を GitHub の Releases から取ってくる（無ければ何もしない）
#   使い方：GH_TOKEN=... bash prev_release.sh 1.12.23   → GITHUB_OUTPUT に zip=<場所>
set -euo pipefail
me="$1"
prev=$(gh api "repos/$GITHUB_REPOSITORY/releases?per_page=100" \
  --jq '.[] | select((.draft or .prerelease) | not) | .tag_name | select(startswith("gate-v")) | ltrimstr("gate-v")' |
  { cat; echo "$me"; } | sort -Vu | grep -Fx -B1 "$me" | head -n1)
if [ "$prev" = "$me" ]; then echo "前のリリースはありません"; exit 0; fi
mkdir -p prev
name="PADDOCK_GATE_v${prev}_Windows.zip"
curl -fsSL --retry 3 -o "prev/$name" "https://github.com/$GITHUB_REPOSITORY/releases/download/gate-v$prev/$name"
echo "前のリリース: v$prev"
echo "zip=prev/$name" >> "${GITHUB_OUTPUT:-/dev/null}"
