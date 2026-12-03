# Invariant Subspace Problem (Hilbert Space Disproof)

Standalone Lean 4 / Palomar disproof of the **Hilbert-space Invariant Subspace Problem**
(`InvariantSubspaceProblem.Invariant_subspace_problem` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean)):

> Constructs a bounded linear contraction on `lp (fun _ : ℕ => ℂ) 2` with no nontrivial closed
> invariant subspace.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build InvariantSubspaceProblem Solution
lake build Challenge
./scripts/verify-comparator.sh
```

Submitted to the [Palomar Registry](https://submit.palomar-registry.org/) via `comparator.json`.
