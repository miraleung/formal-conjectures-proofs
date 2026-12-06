# Disproof of Jaeger's Petersen Coloring Conjecture

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) disproof of Jaeger's 1988 Petersen coloring conjecture (`PetersenColoringConjecture.petersen_coloring_conjecture`), matching `google-deepmind/formal-conjectures` verbatim.

## Theorem

It is false that every finite bridgeless cubic graph admits a Petersen coloring. We construct an explicit 52-vertex, 78-edge bridgeless cubic graph with 3-fold rotational symmetry, certify 3-regularity and bridgelessness via explicit edge-avoiding detour walks, and refute Petersen colorability by a three-stage compositional multipole certificate without `native_decide`.

## Reference

- Jan Goedgebeur, Jorik Jooken, Edita Máčajová, Davide Mattiolo, Giuseppe Mazzuoccolo, and Nikolay Ulyanov, *Disproving the Petersen Coloring Conjecture: Theoretical Analysis and an Infinite Family of Counterexamples* (`arXiv:2608.10028`, August 2026).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build PetersenColoring Solution
./scripts/verify-comparator.sh
```
