# Erdős Problem 876, Part (i) (Disproof)

Lean 4 formalization disproving `Erdos876.erdos_876.parts.i` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/876.lean`).

## Theorem

There is **no** infinite subset-sum-free set $A = \{a_1 < a_2 < \cdots\} \subset \mathbb{N}_{>0}$
(where no element $a \in A$ is a sum of distinct smaller elements of $A$) satisfying
$a_{n+1} - a_n < n$ for all sufficiently large $n$.

## Proof Idea

Assuming such an infinite subset-sum-free set $A$ exists:

1. **Five-way partition (`Erdos876PartA`)**: after a finite divisibility reduction and polynomial
   dyadic-growth estimate, Rademacher binary-digit splitting combined with Eggleston's countability
   lemma and Burr–Erdős syndeticity partitions a clean subset $B \subseteq A$ into five pairwise
   disjoint pieces $(U, B_1, B_2, R, C_{\mathrm{irr}})$ providing full modular coverage, two
   syndetic subset-sum sets, an infinite remainder $R$, and an infinite irrational-killing set
   $C_{\mathrm{irr}}$.
2. **Hartman / Griesmer thick-sumset contradiction (`Erdos876PartB`)**: constructing finite
   probability weights on $\mathrm{subsetSums}(U)$ (killing rational frequencies) and
   $\mathrm{subsetSums}(C_{\mathrm{irr}})$ (killing irrational frequencies) and applying a
   self-contained finite-sum Parseval / Griesmer lemma forces $\mathrm{subsetSums}(B \cap (0, r))$
   to hit elements of $R$, contradicting `IsSubsetSumFree B`.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `subsetSums`,
  `Erdos876.IsSubsetSumFree`, `Erdos876.gap`, and `Erdos876.erdos_876.parts.i`.
- `Solution.lean` — connects `Erdos876.erdos_876.parts.i` to the complete disproof in
  `Erdos876PartsI`.
- `Erdos876PartsI/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos876PartsI/Proof.lean` — full five-way partition and Griesmer thick-sumset disproof
  (`Erdos876.erdos_876_parts_i_proof`).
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
https://submit.palomar-registry.org/.

## Literature Search & Provenance

- **Problem statement:** P. Erdős (1998); J.-M. Deshouillers, P. Erdős, and G. Melfi (1999); `erdosproblems.com/876`.
- **Prior work adapted:** S. A. Burr and P. Erdős, *Completeness properties of perturbed sequences* (1985), combined with Rademacher digit splitting, Eggleston countability, and a finite-sum Hartman/Griesmer thick-sumset Fourier contradiction.
- **Novelty:** Unknown — no exhaustive search of the additive combinatorics literature was performed; no first-presentation or priority claim is made.

## License

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
