#!/usr/bin/env bash
# check-admits.sh — gate on incomplete proofs.
#
# Counts `Admitted.` and the `admit` tactic across Core/ and CaseStudies/ and
# fails if the total exceeds the baseline in scripts/admit-baseline.txt, or if
# an admit appears outside the files listed in ALLOWED_OPEN below.  The
# baseline is 0 and ALLOWED_OPEN is empty: every proof is closed.
set -euo pipefail

cd "$(dirname "$0")/.."

SRC_DIRS=""
for d in Core CaseStudies; do [ -d "$d" ] && SRC_DIRS="$SRC_DIRS $d"; done
SRC_DIRS="${SRC_DIRS# }"
BASELINE_FILE="scripts/admit-baseline.txt"
# Files where open proofs are currently tolerated.  Empty: every proof in
# Core/ and CaseStudies/ is closed.  Add a file here only alongside a
# matching bump of the baseline.
ALLOWED_OPEN=""

baseline=$(tr -d '[:space:]' < "$BASELINE_FILE")

# Count `Admitted.` and the `admit` tactic (word-boundary, ignore "admit" in
# comments is best-effort). `|| true`: a zero-match grep exits 1, which must
# not kill the gate under set -e/pipefail.
if [ -z "$SRC_DIRS" ]; then
  echo "== admit gate =="
  echo "no source directories present; nothing to check."
  exit 0
fi

admitted=$({ grep -rhoE '\bAdmitted\.' $SRC_DIRS || true; } | wc -l | tr -d ' ')
admits=$({ grep -rhoE '\badmit\b' $SRC_DIRS || true; } | wc -l | tr -d ' ')
total=$((admitted + admits))

echo "== admit gate =="
echo "Admitted.        : $admitted"
echo "admit (tactic)   : $admits"
echo "total            : $total"
echo "baseline (max)   : $baseline"

status=0

# 1) No admits allowed outside the tolerated file(s).
stray=$({ grep -rlE '\bAdmitted\.|\badmit\b' $SRC_DIRS || true; } \
        | grep -vxF -f <(printf '%s\n' "$ALLOWED_OPEN") || true)
if [ -n "$stray" ]; then
  echo "FAIL: admits found outside $ALLOWED_OPEN:"
  echo "$stray" | sed 's/^/  - /'
  status=1
fi

# 2) Total must not exceed baseline.
if [ "$total" -gt "$baseline" ]; then
  echo "FAIL: admit total $total exceeds baseline $baseline (new incomplete proofs introduced)."
  status=1
elif [ "$total" -lt "$baseline" ]; then
  echo "NOTE: admit total $total is below baseline $baseline — nice. Please lower $BASELINE_FILE to $total."
fi

if [ "$status" -eq 0 ]; then
  echo "OK: admit gate passed."
fi
exit $status
