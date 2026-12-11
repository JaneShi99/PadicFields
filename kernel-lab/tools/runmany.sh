#!/bin/zsh
# usage: runmany.sh FILE...  -> prints "file seconds maxrssMB"
for f in "$@"; do
  out=$( { /usr/bin/time -l lake env lean $f >/dev/null; } 2>&1 )
  r=$(echo "$out" | awk '/real/{print $1}'); m=$(echo "$out" | awk '/maximum resident/{printf "%d", $1/1048576}')
  echo "$(basename $f .lean) $r $m"
done
