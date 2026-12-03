# The Balister–Győri–Schelp Conjecture

Lean 4 formalization proving `Arxiv.«2607.08630».balister_gyori_schelp_conjecture` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Arxiv/2607.08630/BalisterGyoriSchelp.lean`).

## Theorem

For every $s \ge 2$ and every sequence $v_1, \dots, v_{2^{s-1}} \in \mathbb{F}_2^s \setminus \{0\}$
with $\sum_i v_i = 0$, there exists a perfect matching of $\mathbb{F}_2^s$ (modeled as a bijection
$e : \operatorname{Fin}(2^{s-1}) \times \operatorname{Fin} 2 \simeq \mathbb{F}_2^s$) such that

$$e(i, 0) + e(i, 1) = v_i \qquad (\forall i \in \operatorname{Fin}(2^{s-1})).$$

## Proof Idea

This repository formalizes the proof of Aryeh Lev Zabokritskiy (Yohananov),
*A Proof of the Balister–Győri–Schelp Conjecture on Perfect Matchings with Prescribed Differences*
([arXiv:2611.32557](https://arxiv.org/abs/2611.32557)), resolving the conjecture of Balister, Győri,
and Schelp ([European J. Combin. 32(4), 533–537, 2011](https://doi.org/10.1016/j.ejc.2010.11.008);
stated as Conjecture 1 in [arXiv:2607.08630](https://arxiv.org/abs/2607.08630)).

The proof encodes perfect matchings with prescribed differences inside the squarefree polynomial
ring $\mathbb{Q}[t_1, \dots, t_M]/(t_1^2, \dots, t_M^2)$ via a signed-translation Pfaffian
certificate (`Part1`). Using signed translation matrices and an even-flag adapted basis (`Part2`),
the logarithm/trace expansion is expressed as a sum over binary trees and forests with controlled
$2$-adic valuations (`Part3`). A parity and base-count analysis (`Part4`) shows that the unique
minimizing partition has strictly smaller $2$-adic valuation than all other partitions (`Bridge`),
forcing the certificate coefficient to be nonzero and hence realizing the desired matching.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring
  `𝔽`, `𝔽₂`, and `Arxiv2607_08630.balister_gyori_schelp_conjecture` (canonicalized namespace for
  `Arxiv.«2607.08630».balister_gyori_schelp_conjecture` per Palomar comparator identifier rules).
- `Solution.lean` — connects `Arxiv2607_08630.balister_gyori_schelp_conjecture` to the full proof.
- `BalisterGyoriSchelp/Defs.lean` — shared definitions `𝔽` and `𝔽₂` matching `Challenge.lean`.
- `BalisterGyoriSchelp/Part1.lean` — squarefree polynomial ring, Pfaffian–determinant identity,
  signed translations, matching certificate, and trace formula.
- `BalisterGyoriSchelp/Part2.lean` — signed translation matrices and even-flag adapted basis.
- `BalisterGyoriSchelp/Part3.lean` — binary trees, tree sums, forests, and $2$-adic valuations.
- `BalisterGyoriSchelp/Part4.lean` — pair lemmas, step parity, and base count parity.
- `BalisterGyoriSchelp/Bridge.lean` — combines Parts 1–4 into `Arxiv.«2607.08630».Bridge.prove_bgs`.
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

## License

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
