# Erdős Problem 566 — Disproof of Sparse Ramsey Size Linearity

Lean 4 formalization proving `Erdos566.erdos_566` (disproof of Erdős Problem 566) from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/566.lean`).

## Theorem

It is **false** that every finite graph $G$ whose $k$-vertex induced subgraphs ($k \ge 2$) all
have at most $2k - 3$ edges is Ramsey size linear:

$$\neg\,\forall p\,\forall G : \operatorname{SimpleGraph}(\operatorname{Fin} p),\;
\Bigl(\forall S \subseteq \operatorname{Fin} p,\; |S| \ge 2 \implies e(G[S]) \le 2|S| - 3\Bigr)
\implies \operatorname{IsRamseySizeLinear}(G).$$

## Proof Idea & Provenance

This package is a modular Lean `v4.35.0-rc2` port and Palomar Comparator packaging of the
Apache-2.0 Lean 4.34.0 formalization in
[`Ghuffy1/erdos-566`](https://github.com/Ghuffy1/erdos-566/tree/ac0b12b5cb264a092ef1cdf6304760dcdc4b6328)
by **Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer**, accompanying their preprint
*A locally sparse graph with superlinear Ramsey growth*
([`hexagon:2611.00786v1`](https://hexagonmath.org/2611.00786v1), November 21, 2026).

The proof constructs a fixed $2$-degenerate bipartite (hence locally sparse) counterexample graph
$G$ satisfying $R(G, K_{2^{570m}}) > 2^{1144m - 1}$ for all sufficiently large $m$:

- `Part1` — $2$-degeneracy, layered two-parent systems, sampled Hamming-cube reduction, retuned
  binary pair kernels (retuning the entropy constants from OpenAI's *Ten advances in mathematics
  and theoretical computer science*, Chapter 10), and Krawtchouk foundations.
- `Part2` — exact finite-profile empirical entropy counting, independent Bernoulli sampling, and
  child-layer union bounds.
- `Part3` — hypercube Fourier analysis, negative Krawtchouk spectral estimates, Kleitman–Winston
  independent-set containers, and `Erdos566.original_statement_false`.

Upstream code attribution is preserved in [`NOTICE`](NOTICE): the layered construction and
elementary entropy-counting helpers originate from OpenAI's
[`ten-proofs`](https://github.com/openai/ten-proofs) (`CompactnessAndDegeneracy.lean`, git blob
`0e973d50014e8c800af597ef699ef29b81e42fc6`, Apache-2.0) as adapted in `Ghuffy1/erdos-566`. This
package splits `Erdos566.lean` into three modules under 10,000 lines each, adds Lean `v4.35.0-rc2`
module headers and Mathlib compatibility updates, and exposes `Erdos566.erdos_566` in
`Challenge.lean` and `Solution.lean` matching `FormalConjectures/ErdosProblems/566.lean`.

## References

- **[HHKK26]** Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
  *A locally sparse graph with superlinear Ramsey growth*, Hexagon preprint
  [`hexagon:2611.00786v1`](https://hexagonmath.org/2611.00786v1) (November 21, 2026);
  Lean 4.34.0 formalization at
  [`Ghuffy1/erdos-566`](https://github.com/Ghuffy1/erdos-566/tree/ac0b12b5cb264a092ef1cdf6304760dcdc4b6328).
- **[EFRS93]** P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp,
  *Ramsey size linear graphs*, Combin. Probab. Comput. 2 (1993), no. 4, 389–399
  ([DOI:10.1017/S096354830000078X](https://doi.org/10.1017/S096354830000078X)).
- **Erdős Problem #566** — [erdosproblems.com/566](https://www.erdosproblems.com/566).
- **OpenAI (2026)** — *Ten advances in mathematics and theoretical computer science*,
  Chapter 10, pp. 236–248 ([PDF](https://cdn.openai.com/pdf/ten-proofs-oai.pdf),
  [`openai/ten-proofs`](https://github.com/openai/ten-proofs)).
- **[BTW16]** J. Balogh, A. Treglown, and A. Z. Wagner,
  *Applications of graph containers in the Boolean lattice*, Random Structures Algorithms 49
  (2016), no. 4, 845–872 ([DOI:10.1002/rsa.20666](https://doi.org/10.1002/rsa.20666)).

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring
  `SimpleGraph.graphRamsey`, `SimpleGraph.IsRamseySizeLinear`, and `Erdos566.erdos_566`.
- `Solution.lean` — connects `Erdos566.erdos_566` to the full disproof in `Erdos566`.
- `Erdos566/Defs.lean` — shared definitions `SimpleGraph.graphRamsey` and
  `SimpleGraph.IsRamseySizeLinear` matching `Challenge.lean`.
- `Erdos566/Part1.lean` — $2$-degeneracy, parent systems, sampled-cube reduction, retuned binary
  pair kernels, and Krawtchouk foundations.
- `Erdos566/Part2.lean` — exact finite-profile empirical entropy counting, independent Bernoulli
  sampling, and child-layer union bounds.
- `Erdos566/Part3.lean` — hypercube Fourier analysis, Krawtchouk spectral estimates, containers,
  and `Erdos566.original_statement_false`.
- `NOTICE` — Apache-2.0 upstream attribution notices (`Ghuffy1/erdos-566`, `openai/ten-proofs`,
  and `google-deepmind/formal-conjectures`).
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

Licensed under the [Apache License 2.0](../LICENSE) (matching `Ghuffy1/erdos-566`,
`openai/ten-proofs`, `google-deepmind/formal-conjectures`, and the Palomar template). See
[`NOTICE`](NOTICE) for upstream attribution details.
