# Disproof of Pittel's Second-Moment Conjecture (`arXiv:1701.08900`)

Lean 4 formalization disproving `Arxiv.«1701.08900».second_moment` and
`Arxiv.«1701.08900».second_moment_one_extra_worker` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Arxiv/1701.08900/SecondMoment.lean`).

## Theorems

In a stable matching market with $n$ firms, $n + d_n$ workers ($d_n \ge 1$, $d_n/n \to 0$),
and independent uniform strict preferences, it is false that
$\mathbb{E}[S_n^2] = O((\mathbb{E}[S_n])^2)$, even for $d_n \equiv 1$.

## Proof Idea

Following Tohid Atashbar (2026), we establish an inductive orthant-integral identity for the
first moment giving $\mathbb{E}[S_n] = O(n / \log n)$ and a combinatorial lower bound for
paired matchings with two disjoint derangement blocks giving $\mathbb{E}[S_n^2] = \Omega(n^2 / \log n)$.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring
  `StableMarriage.Unbalanced` and the two negated theorems.
- `Solution.lean` — connects both theorems to their complete disproofs.
- `Arxiv170108900SecondMoment/Defs.lean` — shared `StableMarriage.Unbalanced` definitions.
- `Arxiv170108900SecondMoment/Proof.lean` — complete analytical and combinatorial disproof.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and check.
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

Licensed under the Apache License 2.0 (see the repository-root `LICENSE`).
