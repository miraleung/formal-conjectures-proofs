# Erdős Problem 872, Part (i) (Disproof)

Lean 4 formalization disproving `Erdos872.erdos_872.parts.i` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/872.lean`).

## Theorem

In the Prolonger-first two-player primitive-set saturation game on $\{2, \dots, n\}$, let $L(n)$
denote the minimax final size of the claimed primitive set. Then there is **no** $\varepsilon > 0$
such that $L(n) \ge \varepsilon n$ for all sufficiently large $n$ (equivalently, $L(n) = o(n)$).

## Proof Idea

1. **Elementary self-rough cover (`PartsIArith`)**: for every $A \ge 2$ and $\varepsilon > 0$, all
   but at most $\varepsilon N$ integers in $[1, N]$ are covered by multiples of a finite set of
   self-rough tags $t$ satisfying $A \le N / t \le \sqrt{N}$ and $p \mid t \implies p > N / t$.
   Proved elementarily without Selberg's sieve via maximal $K$-dense prefix factorization,
   primorial periodicity with finite Euler products, Mertens' upper bound, and Turán's second
   moment bound on $\omega(x)$.
2. **Density-halving Shortener strategy (`PartsIDisproof`)**: embedding `L n` into a robust
   sub-downset game envelope $V(b, n)$, a potential-function greedy root-cone sweep over the
   self-rough tags proves the upper-density recursion $c(b) \le c(b + 1) / 2$, forcing
   $c(1) = 0$ and hence $L(n) = o(n)$.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `Erdos872.IsPrimitive`,
  `GamePos`, `legalMoves`, `applyMove`, `startPos`, `gameValueAux`, `gameLength`, `L`, and
  `Erdos872.erdos_872.parts.i`.
- `Solution.lean` — connects `Erdos872.erdos_872.parts.i` to the complete disproof in
  `Erdos872PartsI`.
- `Erdos872PartsI/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos872PartsI/Proof.lean` — elementary self-rough cover and game-envelope disproof
  (`Erdos872.erdos_872_parts_i_proof`).
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and
  verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## License

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
