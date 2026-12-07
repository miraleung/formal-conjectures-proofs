# Erdős Problem 1201 (`Erdos1201.erdos_1201`, `Erdos1201.erdos_1201.variants.epsilon_half`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving Erdős Problem 1201
and its `ε = 1/2` variant unconditionally.

## Main Theorems

- `Erdos1201.erdos_1201`
- `Erdos1201.erdos_1201.variants.epsilon_half`

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos1201 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-1201/comparator.json`.
