# Lean 4 Formalization: Countable Unions of Positional Π⁰₃ Objectives and a Σ⁰₄-Complete Example

Standalone Lean 4 formalization accompanying *Countable Unions of Positional Π⁰₃ Objectives and a Σ⁰₄-Complete Example*.

The integer-score positionality theorem (Corollary 1.2, Appendix A), Borel bounds (Section 5), and opponent-memory lower bounds (Section 6) are formalized end to end. For Theorem 1.1 (Sections 3–4), Lean checks selected combinatorial and transfer steps as listed below.

## Requirements

- [elan](https://github.com/leanprover/elan) (automatically selects Lean `v4.37.0-rc1` from `lean-toolchain`)

## Build and Verify

```bash
lake exe cache get               # fetch prebuilt Mathlib oleans (optional)
lake build                       # build all modules
lake env lean CheckAxioms.lean   # verify axiom dependencies of exported theorems
```

## Paper Correspondence

All main declarations are re-exported in [`PositionalUnions.lean`](PositionalUnions.lean).

| Paper Result | Declaration in `PositionalUnions` | Module |
| --- | --- | --- |
| Corollary 1.2 (Uniform positionality of integer-score W_∃) | `corollary_1_2_positionality` | `PositionalUnions/FiniteListPositionality.lean` |
| Lemma 3.3 (Splicing cut witnesses) | `lemma_3_3_splice` | `PositionalUnions/Pi03Fusion.lean` |
| Lemma 3.4 — depth-switching step (infinitely many strict steps) | `lemma_3_4_descending_rows` | `PositionalUnions/Pi03Fusion.lean` |
| Lemma 3.5 — nested cuts from bounded traces | `lemma_3_5_nested_cuts` | `PositionalUnions/Pi03Fusion.lean` |
| Lemma 4.3 — soundness of separated restarts | `lemma_4_3_separated_restarts` | `PositionalUnions/BlockReturn.lean` |
| Lemma 4.4 — parity projection from two-copy positional strategy to two choices per vertex | `lemma_4_4_two_choices` | `PositionalUnions/BlockReturn.lean` |
| Lemma 4.6 (Testing one play at a time) & union chain hypothesis | `lemma_4_6_losing_loops`, `chain_test_of_components` | `PositionalUnions/BlockReturn.lean` |
| Proposition 5.1 (Σ⁰₄ upper bound) | `proposition_5_1_sigma04_upper` | `PositionalUnions/BorelCompleteness.lean` |
| Lemma 5.2 (Matrix set Σ⁰₄-completeness) | `lemma_5_2_matrix_complete` | `PositionalUnions/BorelCompleteness.lean` |
| Lemma 5.3 (Unimodal block bound) | `lemma_5_3_unimodal_block` | `PositionalUnions/BorelCompleteness.lean` |
| Theorem 5.4 & Corollary 1.2 (Three-letter Σ⁰₄-completeness & positionality) | `theorem_5_4_three_letter` | `PositionalUnions/BorelCompleteness.lean` |
| Proposition 5.5 (Binary-alphabet collapse to Π⁰₃) | `proposition_5_5_binary_pi03` | `PositionalUnions/BorelCompleteness.lean` |
| Proposition 5.7 (Unit-update Σ⁰₄-completeness & positionality) | `proposition_5_7_unit_update` | `PositionalUnions/BorelCompleteness.lean` |
| Proposition 6.1 (Adam's infinite-memory lower bound) | `proposition_6_1_adam_memory` | `PositionalUnions/Arenas.lean` |
| Proposition 6.2 (Opponent memory for W_3) | `proposition_6_2_three_letter_memory` | `PositionalUnions/ThreeLetterMemory.lean` |
| Lemma A.1 (Minimum-history strategy compression) | `lemma_A_1_strategy_compression` | `PositionalUnions/Arenas.lean` |
| Lemma A.2 (Finite-list stability) | `FiniteList.Buffer.certificate` | `PositionalUnions/FiniteLists.lean` |
| Lemma A.3 (Slice gluing) | `lemma_A_3_slice_gluing` | `PositionalUnions/FiniteListPositionality.lean` |
| Theorem A.4 (Graph universality) | `theorem_A_4_graph_universality` | `PositionalUnions/FiniteListPositionality.lean` |
| Corollary A.5 (Finite disjunctions) | `corollary_A_5_finite_disjunction` | `PositionalUnions/FiniteListPositionality.lean` |
| Corollary A.6 (Cardinal-universal targets) | `corollary_A_6_cardinal_universal` | `PositionalUnions/FiniteListPositionality.lean` |
