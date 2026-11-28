#!/usr/bin/env bash
set -euo pipefail
pack=$(cd "$(dirname "$0")" && pwd)
repo=${OMA_CLIENT:-$(cd "$pack/../.." && pwd)}
fc=${OMA_FC:-"$repo/.oma/formal-conjectures"}
wanted=9097e2f90e66d2f6244209cb1c07f7120d17ec53
[[ $(git -C "$fc" rev-parse HEAD) == "$wanted" ]]
case "${1:-}" in
  '') extra=false ;;
  --neighbors-kernel) extra=true ;;
  *) echo 'Usage: bash verify.sh [--neighbors-kernel]' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=1
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/OMAReductions"
cd "$fc"
lake build 'FormalConjectures.ErdosProblems.«28»'
lean=$(elan which lean)
lib=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$scratch:$lib"
cd "$scratch"
"$lean" --version
python3 "$pack/checks/read_upstream.py" "$repo" "$scratch"
compile() {
  local module=$1
  shift
  "$lean" -j1 -DElab.async=false -DwarningAsError=true "$@" -o "$module.olean" "$module.lean"
}
for part in Erdos28_erdos_28_R1 Erdos28_erdos_28_R1_H1_R2 Erdos28_erdos_28_R1_H1_R1; do
  compile "OMAReductions/R_$part"
done
# The pinned upstream certificate contains two unused simp arguments.
compile PublishedFirstSix -Dlinter.unusedSimpArgs=false
modules=(
  Equivalence PublishedBounds EverySumSearch EverySum PrefixData PrefixEight Witness
  FirstSix RootKernel RootSpectrum RootMoments LiteralScale LiteralDensity ForcedPairs UniqueSums
  OneModulus ModularLifts IntervalEnergy CyclicHoles FactorCriterion PrefixConstraints NeighborsScan Neighbors
)
for module in "${modules[@]}"; do
  cp "$pack/lean/$module.lean" "$module.lean"
  sha256sum "$module.lean"
  compile "$module"
done
for module in CapSixBridge CapSixWitness; do
  cp "$pack/lean/$module.lean" "$module.lean"
  sha256sum "$module.lean"
  compile "$module"
done
cp "$pack/checks/Audit.lean" Audit.lean
if "$extra"; then
  for module in NeighborsKernel NeighborsEndpoint; do
    cp "$pack/optional/$module.lean" "$module.lean"
    sha256sum "$module.lean"
    compile "$module"
  done
  sed -i '1i import NeighborsEndpoint' Audit.lean
  printf '%s\n' '#print axioms Astra.Erdos28.Neighbors.forcing_iff' >> Audit.lean
fi
"$lean" -j1 -DElab.async=false -DwarningAsError=true Audit.lean | tee axioms.log
python3 "$pack/checks/check_axioms.py" Audit.lean axioms.log
python3 "$pack/checks/check_witness.py"
python3 "$pack/checks/check_neighbors.py" 229 230 | tee neighbors.log
grep -q '^229 SAT ' neighbors.log
grep -q '^230 UNSAT ' neighbors.log
python3 "$pack/checks/check_binary.py"
