#!/bin/zsh
# kernel_one.sh CLS T: check Lab/K/CLS_T.lean in the kernel (timeout TMO seconds, default 900);
# appends "cls t real user sys maxrssMB rc" to dry/calib/times.txt.
cd "$(dirname "$0")/.."
mkdir -p dry/calib
f=Lab/K/$1_$2.lean; err=dry/calib/$1_$2.err
out=$( { /usr/bin/time -l sh -c "timeout ${TMO:-900} lake env lean $f > $err 2>&1; echo rc=\$? >> $err"; } 2>&1 )
r=$(echo "$out" | awk '/real/{print $1, $3, $5}'); m=$(echo "$out" | awk '/maximum resident/{printf "%d", $1/1048576}')
echo "$1 $2 $r $m $(tail -1 $err)" >> dry/calib/times.txt
