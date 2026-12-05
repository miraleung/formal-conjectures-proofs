# Erdős Problem 81 (`Erdos81.erdos_81`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving Erdős Problem 81:
every chordal graph on $n$ vertices admits a clique edge-partition into at most $n^2/6 + O(n)$ cliques.

## Main Theorem

- `Erdos81.erdos_81`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos81 Solution
./scripts/verify-comparator.sh
```
