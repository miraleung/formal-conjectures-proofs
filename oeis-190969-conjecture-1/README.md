# OEIS A190969 — Zhi-Wei Sun's Supercongruence Conjecture 1

Lean 4 formalization proving `OeisA190969.conjecture_1` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/OEIS/190969.lean`).

## Theorem

Let $a(0) = 0$, $a(1) = 1$, and $a(n+2) = 5a(n+1) - 8a(n)$ ([OEIS A190969](https://oeis.org/A190969)).
For every odd prime $p$,

$$S(p) := \sum_{k=0}^{p-1} \frac{a(4k)\binom{2k}{k}^3}{(-4096)^k} \equiv 0 \pmod{p^2}.$$

## Proof Idea

After checking $p = 3, 5, 7$ directly, the Binet formula for $a(4k)$ over
$\mathbb{Q}(\sqrt{-7})$ together with a truncated Clausen identity expresses
$S(p) \cdot \sqrt{-7} \pmod{p^2}$ as the difference of squares of Legendre
polynomials evaluated at conjugate CM points $u_1, \overline{u}_1 \in \mathbb{Q}(\sqrt{-7})$.

- **Inert primes** ($\left(\frac{-7}{p}\right) = -1$): a Landen-type differential
  operator and Frobenius symmetry show that the Legendre polynomial vanishes modulo $p$
  at $u_1$, forcing the difference of squares to vanish modulo $p^2$.
- **Split primes** ($\left(\frac{-7}{p}\right) = +1$): using the Euclidean domain
  $\mathbb{Z}[\frac{1+\sqrt{-7}}{2}]$ to split $p = \pi \overline{\pi}$, explicit CM
  endomorphisms of the Legendre elliptic curve family and palindromic duality yield
  reduced endomorphism polynomials; Hensel lifting $\sqrt{-7}$ to $\mathbb{Z}/p^2\mathbb{Z}$
  then proves $P_{(p-1)/2}(u_1)^2 \equiv P_{(p-1)/2}(\overline{u}_1)^2 \pmod{p^2}$.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring
  `OeisA190969.a`, `OeisA190969.sMod`, and `OeisA190969.conjecture_1`.
- `Solution.lean` — connects `OeisA190969.conjecture_1` to the complete proof.
- `OeisA190969Conjecture1/Defs.lean` — shared definitions matching `Challenge.lean`.
- `OeisA190969Conjecture1/InertCase.lean` — small primes ($p = 3, 5, 7$), `Quad7`,
  Clausen polynomial identity, and the inert-prime proof.
- `OeisA190969Conjecture1/SplitSetup.lean` — $\mathbb{Q}(\sqrt{-7})$, Euclidean ring
  $\mathbb{Z}[\eta]$, $2$-localized subring $S$, and formal power series setup.
- `OeisA190969Conjecture1/SplitEndo.lean` — explicit CM endomorphisms, palindromic
  duality, and reduced endomorphisms.
- `OeisA190969Conjecture1/SplitFinish.lean` — Hensel lift, mod-$p$ GCD lemma,
  mod-$p^2$ split-prime congruence, and `conjecture_1_proof`.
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

## Literature Search & Provenance

- **Conjecture origin:** Posed by Zhi-Wei Sun (March 13, 2013) in [OEIS A190969](https://oeis.org/A190969) and [arXiv:1211.1588](https://arxiv.org/abs/1211.1588).
- **Classical ingredients adapted:** Clausen's hypergeometric square identity (1828), Landen-type differential operators for inert primes in $\mathbb{Q}(\sqrt{-7})$, and explicit CM endomorphisms of the Legendre family with Hensel lifting for split primes.
- **Novelty:** Unknown — while `arXiv:1211.1588` and `OEIS A190969` state the conjecture without proof, no exhaustive search of subsequent supercongruence literature was performed. No first-presentation or priority claim is made.

## License

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
