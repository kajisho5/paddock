#!/usr/bin/env bash
# 渡したバージョンの1つ前の配布 zip を GitHub の Releases から取ってくる（無ければ何もしない）
#   使い方：GH_TOKEN=... bash prev_release.sh GATE 1.13.0   → GITHUB_OUTPUT に zip=<場所>
set -euo pipefail
kind="$1" me="$2"
tag="$(echo "$kind" | tr '[:upper:]' '[:lower:]')-v"
prev=$(gh api "repos/$GITHUB_REPOSITORY/releases?per_page=100" --paginate \
  --jq ".[] | select((.draft or .prerelease) | not) | .tag_name | select(startswith(\"$tag\")) | ltrimstr(\"$tag\")" |
  { cat; echo "$me"; } | sort -Vu | grep -Fx -B1 "$me" | head -n1)
if [ "$prev" = "$me" ]; then echo "前のリリースはありません"; exit 0; fi
mkdir -p prev
name="PADDOCK_${kind}_v${prev}_Windows.zip"
curl -fsSL --retry 3 -o "prev/$name" "https://github.com/$GITHUB_REPOSITORY/releases/download/$tag$prev/$name"
echo "前のリリース: v$prev"
echo "zip=prev/$name" >> "${GITHUB_OUTPUT:-/dev/null}"
