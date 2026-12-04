# Disproof of Erdős Problem 60

Standalone Lean 4 (`v4.35.0-rc2`) Palomar project disproving `Erdos60.erdos_60` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/60.lean).

## Theorem

Disproves that there exists `c > 0` such that every sufficiently large `n`-vertex graph with
strictly more than `ex(n; C_4)` edges contains at least `c * sqrt(n)` copies of `C_4`.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos60 Solution
./scripts/verify-comparator.sh
```
