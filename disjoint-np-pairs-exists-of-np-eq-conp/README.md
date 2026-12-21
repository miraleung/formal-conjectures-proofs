# Complete Disjoint NP Pair from $\mathrm{NP} = \mathrm{coNP}$

Complete, sorry-free Lean 4 proof of
`DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/DisjointNPPairs.lean):

> If $\mathrm{NP} = \mathrm{coNP}$, then there exists a complete disjoint $\mathrm{NP}$ pair
> (Glaßer, Selman, Sengupta, and Zhang, *Disjoint NP-pairs*, SIAM J. Comput. 33 (2004), 1369–1416;
> Pudlák, *Incompleteness in the finite domain*, Bull. Symbolic Logic 23 (2017), 405–441).

The proof constructs an explicit universal bounded-time `FinTM2` language `univNP` and proves it is
$\mathrm{NP}$-complete under polynomial-time many-one reductions (`IsPolyTime`), from which
`(univNP, univNPᶜ)` is a complete disjoint $\mathrm{NP}$ pair whenever $\mathrm{NP} = \mathrm{coNP}$.

## Build & Verify

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2`
- **Build command:** `lake build`
- **Permitted axioms:** `propext`, `Classical.choice`, `Quot.sound`
- **Palomar Registry submission:** <https://submit.palomar-registry.org/>
