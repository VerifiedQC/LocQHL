#!/usr/bin/env bash
# line-counts.sh — the line counts of Table 1 of the paper (size of the Rocq
# mechanization in lines, excluding QuantumLib).  Each row is the sum of
# `wc -l` over the files listed after it.  CaseStudies/Common.v and
# CaseStudies/Derived.v are shared by the case studies and belong to no row.
set -euo pipefail
cd "$(dirname "$0")/.."

total=0
row() {
  local name="$1"; shift
  local n
  n=$(cat "$@" | wc -l | tr -d ' ')
  total=$((total + n))
  printf '%-26s %6d   %s\n' "$name" "$n" "$*"
}
finish() { printf '%-26s %6d\n\n' "Total" "$total"; total=0; }

echo "Logic"
row "Syntax"       Core/Syntax.v Core/ListFacts.v
row "Semantics"    Core/QuantumActions.v Core/SemanticDomain.v Core/Semantics.v Core/WellFormed.v \
                   Core/TraceFacts.v Core/Denotation.v Core/Configurations.v
row "Assertions"   Core/Assertions.v
row "Proof rules"  Core/Rules.v
row "Soundness"    Core/SoundnessFacts.v Core/Distributed.v Core/DistributedTot.v Core/Soundness.v
row "Completeness" Core/WlpFacts.v Core/ProgCompleteness.v Core/Completeness.v \
                   Core/SchedulerIndependence.v Core/Main.v
finish

echo "Case studies"
row "Teleportation"            CaseStudies/Teleportation.v CaseStudies/BellComplete.v
row "Entanglement swapping"    CaseStudies/EntanglementSwapping.v CaseStudies/SwapComplete.v
row "Distillation"             CaseStudies/Distillation.v CaseStudies/DistillGood.v CaseStudies/GoodLocal.v \
                               CaseStudies/Blocks.v CaseStudies/DiagPred.v
row "Non-local CNOT"           CaseStudies/NonlocalCNOT.v CaseStudies/NonlocalCNOTComplete.v
row "Remote state preparation" CaseStudies/RSP.v
row "Phase choice"             CaseStudies/PhaseChoice.v
finish
