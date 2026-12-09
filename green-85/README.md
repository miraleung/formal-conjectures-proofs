# Green's Open Problem 85 — Carbery's Rectangle Problem (Disproof)

Standalone Lean 4 Palomar submission package disproving `Green85.green_85` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/85.lean).

The compared `Challenge.lean` theorem establishes the bare negation
`¬ (∃ c > 0, ∀ A, ...)`. Internally, `Green85/Proof.lean` adapts Vjekoslav Kovač's
characteristic-3 quadratic-tower construction ([hexagon:2611.01444v1](https://hexagonmath.org/2611.01444v1))
to show that for every `c > 0`, there exists an open subset `A ⊆ [0, 1]²` of positive
measure `α` such that every axis-parallel rectangle with all four corners in `A` has area
strictly less than `c α²`. Neither the full asymptotic limit `F(α)/α² → 0` over all
sufficiently small `α` nor Kovač's explicit logarithmic bounds are formalized.

## References

- Vjekoslav Kovač, *Nontrivial bounds for Carbery's rectangle problem*, [hexagon:2611.01444v1](https://hexagonmath.org/2611.01444v1).
- Ben Green, *100 open problems* (Problem 85), [open-problems.pdf](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.85).
- Anthony Carbery, Michael Christ, and James Wright, *Multidimensional van der Corput and sublevel set estimates*, J. Amer. Math. Soc. 12 (1999), 981–1015.

## Verification

- Registry: https://palomar-registry.org/
- Toolchain: `leanprover/lean4:v4.35.0-rc2`
- Axioms: standard Lean 4 axioms only (`propext`, `Quot.sound`, `Classical.choice`)
- `Solution.lean` is completely `sorry`-free.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `green-85/comparator.json`.
