# Erdős Problem 156

Standalone Lean 4 / Palomar proof of **Erdős Problem 156** (`Erdos156.erdos_156` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/156.lean)):

> The minimum size of an inclusion-maximal Sidon subset of `{1, ..., N}` is `O(N^(1/3))`.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build Erdos156 Solution
lake build Challenge
./scripts/verify-comparator.sh
```

Submitted to the [Palomar Registry](https://submit.palomar-registry.org/) via `comparator.json`.
