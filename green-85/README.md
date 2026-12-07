# Green's Open Problem 85 — Carbery's Rectangle Problem (Disproof)

Standalone Lean 4 Palomar submission package disproving `Green85.green_85` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/85.lean).

The compared `Challenge.lean` theorem establishes the bare negation
`¬ (∃ c > 0, ∀ A, ...)`. Internally, `Green85/Proof.lean` formalizes the qualitative
disproof (`F(α)/α² → 0`) from Vjekoslav Kovač's characteristic-3 quadratic-tower
construction ([hexagon:2611.01444v1](https://hexagonmath.org/2611.01444v1)).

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
