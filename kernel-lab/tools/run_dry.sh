#!/bin/zsh
# run_dry.sh OUTDIR [JOBS]: run the jobs of OUTDIR/jobs.txt (tools/plan_jobs.py), JOBS at a time.
# CROSS, PK and PERTURB are passed on to the dry run (see Lab/Dry.lean).
cd "$(dirname "$0")/.."
out=$1; jobs=${2:-14}
xargs -P $jobs -L 1 sh -c 'python3 tools/dryrun.py $0 $1 $2 '"$out"'/$0_$1 2>'"$out"'/$0_$1.err; echo "$0 $1 $2 rc=$?" >> '"$out"'/done.txt' < $out/jobs.txt
echo "ALL DONE" >> $out/done.txt
