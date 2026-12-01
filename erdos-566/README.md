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

## Proof Idea

Following Howe, Huffman, Kohlmeyer, and Kruer (2026), the proof constructs a $2$-degenerate
(hence locally sparse) counterexample family via a sampled hypercube reduction (`Part1`),
establishes exact finite-profile empirical entropy counts and independent Bernoulli child-layer
union bounds (`Part2`), and combines hypercube Fourier analysis, Krawtchouk polynomial spectral
estimates, and a container argument (`Part3`) to show superlinear Ramsey growth.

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
