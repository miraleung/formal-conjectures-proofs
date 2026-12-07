# Erdős Problem 664 — Disproof of the Block-Design Variant

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) disproof of the pairwise-balanced block-design variant of Erdős Problem 664 (`Erdos664.erdos_664.variants.block_design`), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/664.lean) (negated for disproof).

## Theorem

It is false that for every $c > 0$ there exists $K \in \mathbb{N}$ such that every pairwise balanced block design $A_1, \dots, A_m \subseteq \{1, \dots, n\}$ with $|A_i| > c\sqrt{n}$ admits a transversal $B \subseteq \{1, \dots, n\}$ satisfying $1 \le |B \cap A_i| \le K$ for all $i$.

In fact, this fails already at $c = 1/4$: for every $K \in \mathbb{N}$ and a sufficiently large prime $q$, a subset $R \subseteq \mathrm{PG}(2, q)$ induces a pairwise balanced block design where every block has size strictly greater than $(q+1)/4 > \frac{1}{4}\sqrt{|R|}$, yet no transversal of the induced design has intersection at most $K$ with every block.

## References

- Jiaxi Nie, *Block Designs with Large Transversal-Block Intersections*, [arXiv:2609.07736](https://arxiv.org/abs/2609.07736) (2026).
- Paul Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica 1 (1981), 25–42, [doi:10.1007/BF02579174](https://doi.org/10.1007/BF02579174).
- Erdős Problem #664, [erdosproblems.com/664](https://www.erdosproblems.com/664).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos664 Solution
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-664-block-design/comparator.json`.
