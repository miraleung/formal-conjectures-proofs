# Erdős Problem 1063 Improved Upper Bound (`Erdos1063.erdos_1063.better_upper`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving a subexponential
upper bound `n_k = O(exp(12 k log log k / log k)) = o(k * lcm(1, ..., k - 1))` for
Erdős Problem 1063.

## Main Theorem

- `Erdos1063.erdos_1063.better_upper.answer`: `fun k => Real.exp (12 * (k : ℝ) * Real.log (Real.log k) / Real.log k)`
- `Erdos1063.erdos_1063.better_upper`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos1063 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-1063-upper/comparator.json`.
