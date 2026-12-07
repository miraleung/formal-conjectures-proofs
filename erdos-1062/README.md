# Erdős Problem 1062 Part (ii) — Standalone Lean 4 Proof

Standalone Lean 4 (`v4.35.0-rc2`) proof of `Erdos1062.erdos_1062.parts.ii` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1062.lean).

## Statement

Let $f(n)$ be the largest cardinality of a fork-free subset $A \subseteq \{1, \dots, n\}$
(no element of $A$ divides two distinct other elements of $A$). `Challenge.lean` exports
`Erdos1062.erdos_1062.parts.ii`: the limiting density $l = \lim_{n \to \infty} f(n)/n$
exists and is irrational (`parts.i` is out of scope). Internally, the proof establishes the
exact formula $f(n) = U(n)$ for all $n \ge 1$ and computes the limit $c$ before proving
`Irrational c`.

## Proof Overview

1. **`{2,3}`-grid upper bound and limiting density (`Erdos1062/Ws43/Erdos1062Grid.lean`)**:
   Decomposes $\{1, \dots, n\}$ by $6$-coprime parts, bounds each `{2,3}`-grid slice by $R(n/m)$
   with forced-loss pairing on the region $B$ to get $f(n) \le U(n)$, and proves $U(n)/n \to c$.
2. **Certified lower bound (`Erdos1062/Ws43/Erdos1062Lower*.lean`, `Erdos1062/Ws43/Erdos1062Closure*.lean`)**:
   Constructs an explicit fork-free subset of size $U(n)$ for all $n \ge 1$, establishing $f(n) = U(n)$.
3. **Irrationality of $c$ (`Erdos1062/Ws43/Erdos1062Rotation.lean`, `Erdos1062Davenport.lean`, `Erdos1062AuxPoly.lean`, `Erdos1062Roth.lean`, `Erdos1062Compound.lean`, `Erdos1062Lattice.lean`, `Erdos1062Dichotomy.lean`, `Erdos1062Hyperplane*.lean`, `Erdos1062Subspace*.lean`, `Erdos1062Bridge1.lean`)**:
   Expresses $c$ through irrational rotation sums and proves a self-contained three-place Rational
   Subspace Theorem (Davenport's lemma, Siegel auxiliary polynomial, Roth's lemma, exterior
   compounds, lattice dichotomy, and hyperplane finiteness) to deduce `Irrational c`.

## References

- Liam Kruer and Jensen Kohlmeyer, *An exact formula for fork-free sets of integers and the irrationality of their density*, [hexagon:2611.00774v1](https://hexagonmath.org/2611.00774).
- Paul Erdős, [Erdős Problem 1062](https://www.erdosproblems.com/1062).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos1062 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-1062/comparator.json`.
