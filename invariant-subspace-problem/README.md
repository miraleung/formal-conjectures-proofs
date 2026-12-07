# Invariant Subspace Problem (Hilbert Space Disproof)

Standalone Lean 4 / Palomar disproof of the **Hilbert-space Invariant Subspace Problem**
(`InvariantSubspaceProblem.Invariant_subspace_problem` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/InvariantSubspaceProblem.lean)):

> The exported `Challenge.lean` theorem establishes the bare negated universal
> `¬ ∀ (H : Type) ...` refuting the Hilbert-space invariant subspace conjecture.
> Internally, `InvariantSubspaceProblem.lean` witnesses this via `IspPartC.limitOp`,
> a bounded linear contraction on `lp (fun _ : ℕ => ℂ) 2` with no nontrivial closed
> invariant subspace, formalizing [hexagon:2612.00240](https://hexagonmath.org/2612.00240).

## References

- Claude (Anthropic), *A counterexample to the invariant subspace problem on $\ell^2$*, [hexagon:2612.00240](https://hexagonmath.org/2612.00240).
- Isabelle Chalendar and Jonathan R. Partington, *Recent perspectives on the Invariant Subspace Problem*, [arXiv:2507.21834](https://arxiv.org/abs/2507.21834) (July 2025).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build InvariantSubspaceProblem Solution
lake build Challenge
./scripts/verify-comparator.sh
```

Submitted to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `invariant-subspace-problem/comparator.json`.
