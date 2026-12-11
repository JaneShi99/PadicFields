#!/bin/zsh
# run_calib.sh [LIST] : kernel_one.sh for every "cls t" line of LIST (default dry/calib/fields.txt),
# JOBS at a time (default 6).
cd "$(dirname "$0")/.."
xargs -P ${JOBS:-6} -L 1 zsh tools/kernel_one.sh < ${1:-dry/calib/fields.txt}
echo DONE >> dry/calib/times.txt
