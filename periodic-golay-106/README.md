# Periodic Golay Pair of Length 106

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) proof of **`Arxiv2408_15611.exists_periodic_golay_pair_106`** (canonicalized namespace for `Arxiv.«2408.15611».exists_periodic_golay_pair_106` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.15611/PeriodicGolayPairs.lean)).

## Theorem

There exist two binary ($\pm 1$) sequences $A, B$ of length $106$ whose periodic autocorrelations sum to zero at every nonzero cyclic shift $s \in \mathrm{Fin}\,106 \setminus \{0\}$.

## Proof Overview

`PeriodicGolay106.lean` exhibits an explicit length-106 periodic Golay pair encoded as two 106-bit natural-number masks (`mA106`, `mB106`). Using shift-reversal invariance (`periodic_autocorrelation_neg` and `is_periodic_golay_pair_iff_half_range`), it suffices to check shifts $s \in \{1, \ldots, 53\}$. A balanced binary-tree sum (`treeSum`) lets Lean's kernel check all 53 half-range shifts via `decide` (zero `native_decide`, zero `sorry`, standard Lean axioms only).

## References

- Peiwei Wu and Qian Peng, *Periodic Golay pairs of length 106*, Hexagon (2026), [hexagon:2611.01342v1](https://hexagonmath.org/2611.01342v1) (source of the length-106 witness pair).
- Tyler Lumsden, Ilias Kotsireas, and Curtis Bright, *New Results on Periodic Golay Pairs*, Mathematics of Computation (2025), [arXiv:2408.15611](https://arxiv.org/abs/2408.15611), [doi:10.1090/mcom/4096](https://doi.org/10.1090/mcom/4096).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build PeriodicGolay106 Solution
lake build Challenge
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `periodic-golay-106/comparator.json`.
