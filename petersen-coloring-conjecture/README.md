# Disproof of Jaeger's Petersen Coloring Conjecture

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) disproof of Jaeger's 1988 Petersen coloring conjecture (`PetersenColoringConjecture.petersen_coloring_conjecture`), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/PetersenColoringConjecture.lean) (negated for disproof).

## Theorem

It is false that every finite bridgeless cubic graph admits a Petersen coloring. We construct an explicit 52-vertex, 78-edge bridgeless cubic graph with 3-fold rotational symmetry, certify 3-regularity and bridgelessness via explicit edge-avoiding detour walks, and refute Petersen colorability by a three-stage compositional multipole certificate without `native_decide`.

## References

- Jan Goedgebeur, Jorik Jooken, Edita Máčajová, Davide Mattiolo, Giuseppe Mazzuoccolo, and Nikolay Ulyanov, *Disproving the Petersen Coloring Conjecture: Theoretical Analysis and an Infinite Family of Counterexamples*, [arXiv:2608.10028](https://arxiv.org/abs/2608.10028) (2026).
- François Jaeger, *Nowhere-zero flow problems*, in Selected Topics in Graph Theory 3, Academic Press (1988), pp. 71–95.
- Wikipedia, [Petersen graph — Petersen coloring conjecture](https://en.wikipedia.org/wiki/Petersen_graph#Petersen_coloring_conjecture).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build PetersenColoring Solution
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `petersen-coloring-conjecture/comparator.json`.
