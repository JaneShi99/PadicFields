#!/bin/bash
# usage: scripts/run_capped.sh COMMAND...
#
# Run a command inside a systemd user slice with a limit on memory and no swap. Everything that
# runs in the slice together may use at most that much; what goes over is killed by the kernel,
# inside the slice only, and the rest of the machine stays reachable. A check of one file of
# `Enumeration` can take several GB, and a Lean computation of unknown size can take all there
# is: on 29 November 2026 two uncapped trials of 12 GB cut the user off this machine.
#
#   CAPPED_SLICE   the slice (default: claude.slice)
#   CAPPED_MEMORY  the limit (default: 6G, for a machine with 15 GB)
#
# To stop everything in the slice at once:
#   systemctl --user kill --signal=SIGKILL claude.slice
slice=${CAPPED_SLICE:-claude.slice}
systemctl --user start "$slice"
systemctl --user set-property --runtime "$slice" MemoryMax="${CAPPED_MEMORY:-6G}" MemorySwapMax=0
exec systemd-run --user --slice="$slice" --scope -q -p OOMPolicy=kill "$@"
