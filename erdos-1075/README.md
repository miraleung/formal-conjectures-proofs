# Disproof of Erdős Problem 1075

Lean 4 formalization proving the disproof `Erdos1075.erdos_1075` of Erdős Problem 1075 from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/1075.lean`), formalizing Qiyuan Gu's 2026 counterexample
(`hexagon:2611.01428v1`).

## Theorem

It is **false** that for every $r \ge 3$ there exists a constant $c_r > r^{-r}$ such that for every
$\varepsilon > 0$ there is a function $m(n) \to \infty$ for which every sufficiently large
$r$-uniform hypergraph $H$ on $n$ vertices with at least $(1 + \varepsilon)(n/r)^r$ edges contains
an induced subgraph on $m(n)$ vertices with at least $c_r m(n)^r$ edges:

$$\neg\Bigl(\forall r \ge 3,\;\exists c > r^{-r},\;\forall \varepsilon > 0,\;\exists m(n) \to \infty,\;
\forall^{\infty} n,\;\forall H \text{ $r$-uniform on } [n],\;
|H| \ge (1+\varepsilon)\left(\frac{n}{r}\right)^r \implies
\exists S \subseteq [n],\; |S| = m(n) \wedge |H[S]| \ge c |S|^r\Bigr).$$

## Proof Idea

Following Qiyuan Gu (2026), we refute the universal statement at $r = 5$:

1. **Base hypergraphs $G_n$**: For each $n \ge 2$, construct an explicit $5$-uniform hypergraph
   $G_n$ on $2n + 7$ vertices $\{A_i, B_i : i \in \mathbb{Z}/n\mathbb{Z}\} \cup \{C, U, V, W, D_0, D_1, D_2\}$
   consisting of cyclic $3$-uniform link hypergraphs $H_1, H_2$ attached to $\{W, U\}$ and
   $\{W, V\}$ respectively, together with the single edge $\{U, V, D_0, D_1, D_2\}$.
2. **Lagrangian upper bound**: Using a telescoping potential $\psi(x) = \min(x - x^2/2, 1/2)$
   (Lemma 4), a coupled two-sequence defect inequality (Lemma 5), and a linear-chain polynomial
   bound $P_{T_L} \le 5^{-5}$ (Lemma 6), deleting the minimum-weight $A_k$-vertex yields the
   cyclic Lagrangian bound $P_{G_n}(w) \le 5^{-5} + \frac{1}{24n}$ for every probability vector $w$
   (Proposition 2).
3. **Unbalanced blow-ups $B_{n,M}$**: Replacing each vertex $v$ of $G_n$ by a class of size
   $\mathrm{sz}(v) \in \{6nM, 3nM, 6M, 6(n-1)M, 2M\}$ gives a $5$-uniform hypergraph $B_{n,M}$ on
   $N = 30nM$ vertices with exact edge count
   $$|B_{n,M}| = \left(1 + \frac{1}{4(3n)^3}\right)\left(\frac{N}{5}\right)^5,$$
   while every nonempty induced subgraph on $S$ vertices satisfies
   $|B_{n,M}[S]| = |S|^5 P_{G_n}(w_S) \le \left(5^{-5} + \frac{1}{24n}\right)|S|^5$.
   Choosing $n$ large enough that $5^{-5} + \frac{1}{24n} < c$, setting
   $\varepsilon = \frac{1}{4(3n)^3}$, and taking $M$ arbitrarily large contradicts the conjectured
   bound.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) inlining
  `Finset.IsUniform` and `Finset.hypergraphInduce` verbatim from
  `FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite` and declaring
  `Erdos1075.erdos_1075`.
- `Solution.lean` — connects `Erdos1075.erdos_1075` to the complete proof in `Erdos1075`.
- `Erdos1075.lean` — root library module re-exporting `Erdos1075.Defs` and `Erdos1075.Proof`.
- `Erdos1075/Defs.lean` — shared definitions (`Finset.IsUniform` and `Finset.hypergraphInduce`)
  matching `Challenge.lean`.
- `Erdos1075/Proof.lean` — complete Lean 4 proof of `Erdos1075.erdos_1075_proof` (Lemmas 4–6,
  Proposition 2, construction of $G_n$ and $B_{n,M}$, and final contradiction).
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

Licensed under the Apache License 2.0 (matching `google-deepmind/formal-conjectures` and the
Palomar template).
