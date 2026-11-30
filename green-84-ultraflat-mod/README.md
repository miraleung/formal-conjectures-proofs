# Green's Open Problem 84 — Modular Ultraflat Variant

Lean 4 formalization proving `Green84.green_84.variants.ultraflat_mod` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/GreensOpenProblems/84.lean`, PR [#8717](https://github.com/google-deepmind/formal-conjectures/pull/8717)).

## Theorem

There exist an infinite set $Q \subset \mathbb{N}$, a constant $C \in \mathbb{R}$, and subsets
$A_q \subset \mathbb{Z}/q\mathbb{Z}$ such that

$$\lim_{\substack{q \to \infty \\ q \in Q}} \frac{|A_q|}{q^{1/3}} = 1
\quad\text{and}\quad
\left|\sum_{a \in A_q} e\!\left(\frac{ar}{q}\right)\right| \le C q^{1/6}
\quad (q \in Q,\; r \in (\mathbb{Z}/q\mathbb{Z}) \setminus \{0\}).$$

## Proof Idea

For every odd prime $p \ge 3$, set $q = p^3 - 1$ and fix a generator $g$ of
$\mathbb{F}_{p^3}^\times$. Taking $A_q \subset \mathbb{Z}/q\mathbb{Z}$ to be the discrete
logarithms (base $g$) of the $p$-element affine line $\mathbb{F}_p + g \subset \mathbb{F}_{p^3}^\times$
gives $|A_q| = p = (q + 1)^{1/3} \sim q^{1/3}$. Each nonzero frequency $r \in \mathbb{Z}/q\mathbb{Z}$
pulls back to a nontrivial multiplicative character $\chi$ of $\mathbb{F}_{p^3}^\times$, so

$$\left|\sum_{a \in A_q} e\!\left(\frac{ar}{q}\right)\right|
= \left|\sum_{x \in \mathbb{F}_p} \chi(x + g)\right| \le 2\sqrt{p} \le 3 q^{1/6}$$

by Katz's character sum estimate, proved self-containedly here via Stepanov's auxiliary polynomial
method, Euler–Newton power sums, Gauss sums, and splitting-field trace identities.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring
  `Green84.additiveChar`, `Green84.fourierMod`, and `Green84.green_84.variants.ultraflat_mod`.
- `Solution.lean` — connects `Green84.green_84.variants.ultraflat_mod` to the full proof.
- `Green84UltraflatMod/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Green84UltraflatMod/KatzBound.lean` — Stepanov's method, Euler–Newton / Gauss sums,
  Euler product truncation, splitting-field trace bridge, and `Green84Proof.katz_char_sum_bound`.
- `Green84UltraflatMod/Ultraflat.lean` — discrete-log Bose–Chowla construction and asymptotic
  size / Fourier bounds (`Green84.ultraflat_mod_proof`).
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and
  verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## License

Licensed under the [Apache License 2.0](LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
