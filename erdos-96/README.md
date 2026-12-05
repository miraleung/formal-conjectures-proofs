# Erdős Problem 96 (`Erdos96.erdos_96`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization disproving Erdős Problem 96:
the maximum number of unit distances determined by the vertices of a convex $n$-gon is
not $O(n)$.

## Main Theorem

- `Erdos96.erdos_96`: `¬ ((fun n => (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ))`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build Challenge Erdos96 Solution
./scripts/verify-comparator.sh
```
