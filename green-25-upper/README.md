# Green's Open Problem 25 — Upper Bound

Lean 4 formalization proving `Green25.green_25.upper` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/GreensOpenProblems/25.lean`) with the concrete witness
`green_25.upper.answer N = ⌈N^(23/40)⌉`.

## Theorem

Let $S \hat{+} S = \{s_1 + s_2 : s_1, s_2 \in S,\; s_1 \ne s_2\}$ denote the restricted sumset of
$S$, and let $\mathrm{Property25}(k, N)$ assert that $1 \le k \le N$ and every partition
$[N] = A_1 \cup \dots \cup A_k$ into $k$ parts satisfies

$$\left|\bigcup_{i=1}^k (A_i \hat{+} A_i)\right| \ge \frac{1}{10} N.$$

Taking $k(N) = \lceil N^{23/40} \rceil$, we prove:

1. Eventually $1 \le k(N) \le N$;
2. $k(N) = o(N / \log N)$ as $N \to \infty$ (improving the Erdős–Sárközy–Sós upper bound);
3. $\neg(\forall^{\infty} N,\; \mathrm{Property25}(k(N), N))$, i.e., for infinitely many $N$ there exists a partition of $\{1, \dots, N\}$ into $k(N)$ parts whose union of restricted sumsets has size strictly less than $N / 10$.

## Proof Idea

Representing elements of $[2^d]$ as $d$-bit binary words and coloring via a random linear map
$\mathbb{F}_2^d \to \mathbb{F}_2^t$, two distinct words $x, y$ collide in color precisely when
their XOR difference $c = x \oplus y$ lies in the kernel. For a fixed integer sum $s$, the number
of capable nonzero XOR differences is bounded by the multiplicity $h_d(s)$ of ternary digit
representations of $s$ in $\{0, 1, 2\}^d$, whose fractional moments are controlled by the binary
carry-transition tree $T_0(a, b) = (a, a+b)$, $T_1(a, b) = (a+b, b)$. Midpoint concavity of
$u \mapsto u^q$ yields a submultiplicative 8-bit block inequality certified by an explicit
histogram calculation; restricting the resulting $\mathbb{F}_2$-linear coloring to $\{1, \dots, N\}$
produces counterexample partitions into $\lceil N^{23/40} \rceil$ parts with strictly fewer than
$N / 10$ restricted sums, establishing $\neg(\forall^{\infty} N,\; \mathrm{Property25}(k(N), N))$
(counterexamples for infinitely many $N$) in the compared theorem `Green25.green_25.upper`.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring
  `Finset.restrictedSumset`, `Green25.Property25`, `Green25.bestUpper`,
  `Green25.green_25.upper.answer`, and `Green25.green_25.upper`.
- `Solution.lean` — connects `Green25.green_25.upper` to `Green25Upper`.
- `Green25Upper.lean` — root library module re-exporting `Green25Upper.Defs` and
  `Green25Upper.Proof`.
- `Green25Upper/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Green25Upper/Proof.lean` — carry-tree fractional-moment analysis, 8-bit histogram certificate,
  $\mathbb{F}_2$-linear coloring collision average, arbitrary-$N$ prefix restriction, and
  asymptotic $o(N / \log N)$ proof (`Green25.green_25_upper_proof`).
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
https://palomar-registry.org/.

## Upstream Attribution & Provenance

- **Upstream Lean 4 formalization & proof:** Kenta Kitamura ([`KitaKen1/green-25-upper-bound`](https://github.com/KitaKen1/green-25-upper-bound/tree/3a54a688dfc4d7b9c8990bbaeb1a124c075454e4), commit `3a54a688dfc4d7b9c8990bbaeb1a124c075454e4`, Apache License 2.0). This package ports `lean/Green25UpperFC.lean` to Lean v4.35.0-rc2 and packages it for Palomar Comparator verification against `Green25.green_25.upper`. See [`NOTICE`](NOTICE) for full Apache-2.0 attribution details.
- **Problem statement:** Ben Green, *100 open problems* (2024), Problem 25 ([`FormalConjectures/GreensOpenProblems/25.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/25.lean)).
- **Background literature:** P. Erdős, A. Sárközy, and V. T. Sós (1989), *On a conjecture of Roth and some related problems I*, establishing the classical $N / \log N$ upper bound; I. Z. Ruzsa (2004).

## License

Licensed under the [Apache License 2.0](../LICENSE) (see [`NOTICE`](NOTICE) for upstream copyright and modification notices).

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `green-25-upper/comparator.json`.
