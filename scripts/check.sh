#!/usr/bin/env bash
# Rebuild every result from source and print its axiom report.
# Usage: ./scripts/check.sh   (needs elan; the toolchain and Mathlib are pinned)
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== Source hashes"
sha256sum -c evidence/SOURCE-SHA256SUMS.txt

echo "== Fetching the Mathlib build cache"
lake exe cache get

echo "== Building"
lake build

echo "== Axiom reports (${CHECK_JOBS:-4} at a time; set CHECK_JOBS to change)"
mkdir -p out
ls scripts/axioms/*.lean | xargs -P "${CHECK_JOBS:-4}" -I{} sh -c \
  'lake env lean "$1" > "out/$(basename "$1" .lean).log"' _ {}
for f in scripts/axioms/*.lean; do
  echo "-- $f"
  cat "out/$(basename "$f" .lean).log"
done

echo "== Comparing with the recorded reports"
cat out/*.log | sort > out/axioms-now.txt
cat evidence/receipts/axioms-pass1.log evidence/receipts/axioms.log evidence/receipts/axioms[2-6].log evidence/receipts/axioms-six-conditions.log evidence/receipts/axioms-matter-chain.log evidence/receipts/axioms-anomaly-five.log evidence/receipts/axioms-premises-batch1.log evidence/receipts/axioms-determinant-one.log evidence/receipts/axioms-exterior-matter.log evidence/receipts/axioms-frontier-2.log evidence/receipts/axioms-role-register.log evidence/receipts/axioms-exterior-bound.log evidence/receipts/axioms-det-exp.log evidence/receipts/axioms-new-laws.log evidence/receipts/axioms-new-laws-2.log evidence/receipts/axioms-trace-normalisation.log evidence/receipts/axioms-new-laws-3.log evidence/receipts/axioms-native-laws.log evidence/receipts/axioms-bridge.log evidence/receipts/axioms-closure.log evidence/receipts/axioms-role-split.log evidence/receipts/axioms-bridge-minimal.log evidence/receipts/axioms-dimension.log evidence/receipts/axioms-kappa-formation.log evidence/receipts/axioms-burden-family.log evidence/receipts/axioms-tau-self-action.log evidence/receipts/axioms-single-ruler.log evidence/receipts/axioms-upsilon.log evidence/receipts/axioms-generator-correspondence.log evidence/receipts/axioms-tau-reentry.log evidence/receipts/axioms-generator-support.log evidence/receipts/axioms-operator-spine.log evidence/receipts/axioms-replay-fixed.log evidence/receipts/axioms-spine-join.log evidence/receipts/axioms-reentry-derived.log evidence/receipts/axioms-tau-circle.log evidence/receipts/axioms-carrier-patterns.log evidence/receipts/axioms-omega-exists.log evidence/receipts/axioms-transfer-balance.log evidence/receipts/axioms-burden-flow.log evidence/receipts/axioms-burden-symmetry.log evidence/receipts/axioms-generator-drops.log evidence/receipts/axioms-record-burden.log evidence/receipts/axioms-null-separation.log evidence/receipts/axioms-continuum-barrier.log evidence/receipts/axioms-scale-registration.log evidence/receipts/axioms-scale-spaces.log evidence/receipts/axioms-replay-evolution.log evidence/receipts/axioms-arrow-signature.log evidence/receipts/axioms-pair-exchange.log evidence/receipts/axioms-chiral-sector.log evidence/receipts/axioms-replay-identifications.log evidence/receipts/axioms-bilinear-lift.log evidence/receipts/axioms-nonlinear-forcing.log evidence/receipts/axioms-arena-typing.log evidence/receipts/axioms-carrier-count.log evidence/receipts/axioms-burden-additivity.log evidence/receipts/axioms-frame-premise.log evidence/receipts/axioms-future-quotient.log evidence/receipts/axioms-null-and-o.log evidence/receipts/axioms-bridge-from-reentry.log evidence/receipts/axioms-carrier-distinctions.log evidence/receipts/axioms-parity-sector.log evidence/receipts/axioms-future-sufficient.log evidence/receipts/axioms-distinction-time.log evidence/receipts/axioms-status-structure.log evidence/receipts/axioms-carrier-symmetry.log evidence/receipts/axioms-parity-and-reversibility.log evidence/receipts/axioms-generator-extensions.log evidence/receipts/axioms-tau-history.log evidence/receipts/axioms-degenerate-generator.log evidence/receipts/axioms-o-in-carrier.log evidence/receipts/axioms-burden-coverage.log evidence/receipts/axioms-type-admissibility.log evidence/receipts/axioms-type-conservation.log evidence/receipts/axioms-carrier-composes.log evidence/receipts/axioms-repr-action.log evidence/receipts/axioms-burden-is-status.log evidence/receipts/axioms-burden-sign.log evidence/receipts/axioms-fock-join.log evidence/receipts/axioms-typing-erasure.log evidence/receipts/axioms-yukawa-scalar.log evidence/receipts/axioms-development.log evidence/receipts/axioms-lasting-dynamics.log evidence/receipts/axioms-scalar-potential.log evidence/receipts/axioms-spine-interface.log evidence/receipts/axioms-m1-from-carrier.log evidence/receipts/axioms-cp-rephasing.log evidence/receipts/axioms-electric-charge.log evidence/receipts/axioms-counting-and-anomalies.log evidence/receipts/axioms-particle-hole.log evidence/receipts/axioms-romega-recipient.log evidence/receipts/axioms-compatibility-levels.log evidence/receipts/axioms-native-metric.log evidence/receipts/axioms-join-and-limit.log evidence/receipts/axioms-native-scalar.log evidence/receipts/axioms-native-su3.log evidence/receipts/axioms-native-gauge.log evidence/receipts/axioms-native-complex.log evidence/receipts/axioms-condition-neighbourhood.log evidence/receipts/axioms-carrier-contingency.log evidence/receipts/axioms-law-selection.log evidence/receipts/axioms-initial-state.log evidence/receipts/axioms-omega-law.log evidence/receipts/axioms-schur-scalar.log evidence/receipts/axioms-neighbourhood-cases.log evidence/receipts/axioms-cycle-table.log | sort > out/axioms-recorded.txt
diff out/axioms-recorded.txt out/axioms-now.txt && echo "Axiom reports match the recorded ones."
