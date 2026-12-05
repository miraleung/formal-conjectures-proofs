# Written on the Wall II — Conjecture 84 (`WrittenOnTheWallII.GraphConjecture84.conjecture84`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving that for every
finite connected simple graph `G` with positive minimum degree,

`2 * rad(G) / δ(G) ≤ largestInducedTreeSize(G)`.

## Main Theorem

- `WrittenOnTheWallII.GraphConjecture84.conjecture84`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build WowII84 Solution
./scripts/verify-comparator.sh
```
