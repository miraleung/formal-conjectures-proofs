# Proof of Erdős Problem 911

Standalone Lean 4 formalization proving **Erdős Problem 911** (`Erdos911.erdos_911` in `google-deepmind/formal-conjectures`): there exists $f : \mathbb{R} \to \mathbb{R}$ with $f(x)/x \to \infty$ and $C_0$ such that every graph $G$ on $n > 0$ vertices with $e(G) \ge C n$ ($C \ge C_0$) satisfies $\hat{R}(G) > f(C)\,e(G)$.

## Proof Architecture

- `Erdos911/Defs.lean`: Standalone definition of `SimpleGraph.sizeRamsey`.
- `Erdos911/Ws44GraphBase.lean`, `Ws44ProbBase.lean`: Graph utilities, finite product probability, Lovász Local Lemma, Chernoff and Read-$r$ tail inequalities.
- `Erdos911/Ws44PolyRed.lean`, `Ws44LocalSparsityBase.lean`, `Ws44LocalSparsity.lean`: Polynomial degree regularization and local sparsity core extraction.
- `Erdos911/Ws44EntropyBlocks.lean`: Four-stage dense-block LLL and exponential component diversity lower bound.
- `Erdos911/Ws44NarrowDegree.lean`, `Ws44Incidence.lean`: Narrow-degree and exact-right-degree bipartite incidence size Ramsey lower bounds.
- `Erdos911/Ws44Main.lean`, `Solution.lean`: Section 9 assembly proving `Erdos911.erdos_911` matching `Challenge.lean` definitionally with zero `sorry` and standard axioms only.

## References

- Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *Size Ramsey Numbers at High Average Degree*, [hexagon:2611.00762v1](https://hexagonmath.org/2611.00762v1).
- Paul Erdős, *Some of my favourite problems which recently have been solved* (1982), pp. 59–79; [Erdős Problem 911](https://www.erdosproblems.com/911).

## Build & Verify

Toolchain: `leanprover/lean4:v4.35.0-rc2`.

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos911 Solution
./scripts/verify-comparator.sh
```

Packaged for submission to [Palomar Registry](https://palomar-registry.org/).

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-911/comparator.json`.
