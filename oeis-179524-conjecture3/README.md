# OEIS A179524 — Z.-W. Sun Congruence Conjecture 3

Lean 4 formalization proving `OeisA179524.conjecture3` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/OEIS/179524.lean`).

## Theorem

Let

$$a(n) = \sum_{k=0}^{n} (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$$

be the central binomial sum [OEIS A179524](https://oeis.org/A179524). For every prime $p$ with
$p \equiv 11, 13, 17, 19 \pmod{20}$,

$$\sum_{k=0}^{p-1} a(k) \equiv 0 \pmod{p^2}.$$

## Proof Idea

1. **Quadratic ring and Legendre symbol:** Work over $\mathrm{Quad5}(R) = R[s]/(s^2 - 5)$. For
   primes $p \equiv 11, 13, 17, 19 \pmod{20}$, quadratic reciprocity yields $(-5/p) = -1$, so
   $(-5)^{(p-1)/2} \equiv -1 \pmod{p}$.
2. **Formal power series endomorphism mod $p$:** Over $\mathrm{Quad5}(\mathbb{F}_p)$, an explicit
   rational substitution $\varphi(X)$ satisfies the differential identity
   $-5(\varphi^3 + 4\varphi^2 + (2+s)\varphi) = (\varphi')^2 f(X)$ for
   $f(X) = X(X^2 + 4X + 2 + s)$, forcing $[X^{p-1}]\, f(X)^{(p-1)/2} = 0$.
3. **Perturbed Clausen identity mod $p^2$:** Truncated hypergeometric series $y(w)$ and $F(4w(1-w))$
   with parameter $c = 1 - p/2$ both satisfy the same 3rd-order linear ODE $L_3(Y) = 0$ with
   identical constant term, hence agree up to degree $p - 1$. Evaluating at $w = (2+s)/4$ in
   $\mathrm{Quad5}(\mathbb{Z}/p^2\mathbb{Z})$, where $y(w) \equiv 0 \pmod{p}$ implies $y(w)^2 = 0$,
   yields $\sum_{r=0}^{(p-1)/2} A_p(r) (-1/4)^r \equiv 0 \pmod{p^2}$.
4. **Binomial telescoping bridge:** Rewriting $\sum_{n < p} a(n)$ in terms of
   $S(p, j) = \binom{2j}{j}^2 \sum_{n < p} \binom{n}{2j}^2$ and telescoping
   $\sum_{n < p} \binom{n}{k}^2$ mod $p^2$ shows $S(p, \lfloor p/2 \rfloor - r) \equiv
   S(p, \lfloor p/2 \rfloor) A_p(r) \pmod{p^2}$, concluding $\sum_{n < p} a(n) \equiv 0 \pmod{p^2}$.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring
  `OeisA179524.a` and `OeisA179524.conjecture3`.
- `Solution.lean` — connects `OeisA179524.conjecture3` to the full proof.
- `OeisA179524Conjecture3/Defs.lean` — shared definition `OeisA179524.a` matching `Challenge.lean`.
- `OeisA179524Conjecture3/Proof.lean` — complete sorry-free proof exporting
  `OeisA179524.conjecture3_proof`.
- `OeisA179524Conjecture3.lean` — library root importing `Defs` and `Proof`.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and
  verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## Provenance & Literature Status

- **Conjecture origin:** Posed by Zhi-Wei Sun (July 1, 2010) in [OEIS A179524](https://oeis.org/A179524) and [arXiv:0911.5665](https://arxiv.org/abs/0911.5665) (*Open Conjectures on Congruences*).
- **Standard ingredients vs. formalization:** The Lean 4 proof builds on standard ingredients—quadratic reciprocity for $(-5/p) = -1$ (via Mathlib), Clausen's classical 1828 hypergeometric identity and 3rd-order linear ODE, and binomial telescoping—combined with an explicit $\mathrm{Quad5}(\mathbb{F}_p)$ power-series endomorphism argument and a $\bmod p^2$ perturbed Clausen comparison.
- **Novelty status:** While `arXiv:0911.5665` and `OEIS A179524` state the conjecture without proof, an exhaustive search of subsequent supercongruence literature citing them has not been completed. Mathematical novelty and priority are unknown, and no first-presentation or priority claim is made.

## License

Licensed under the Apache License 2.0 (matching `google-deepmind/formal-conjectures`
and the Palomar template).
