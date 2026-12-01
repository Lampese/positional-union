module

public import PositionalUnions.FiniteListPositionality
public import PositionalUnions.BorelCompleteness
public import PositionalUnions.ThreeLetterMemory
public import PositionalUnions.Pi03Fusion
public import PositionalUnions.BlockReturn

/-!
# Countable Unions of Positional Π⁰₃ Objectives and a Σ⁰₄-Complete Example

Exports the main formalized results corresponding to the paper:

* **Corollary 1.2 & Appendix A** (integer-score positionality via finite lists):
  - `lemma_A_1_strategy_compression`: minimum-history strategy compression.
  - `lemma_A_3_slice_gluing`: tight-slice gluing for finite-list certificates.
  - `theorem_A_4_graph_universality`: graph universality for `WExists`.
  - `corollary_1_2_positionality`: uniform positionality of `WExists` on every set-sized arena.
  - `corollary_A_5_finite_disjunction`: uniform positionality of finite disjunctions `WExistsFin`.
  - `corollary_A_6_cardinal_universal`: cardinal-universal ordered target for graphs of size `< κ`.

* **Section 3** (selected steps for `Π⁰₃` fusion):
  - `lemma_3_3_splice`: splicing backward-closed cut witnesses (`Pi03Fusion.splice`).
  - `lemma_3_4_descending_rows`: depth-switching step yielding infinitely many strict steps
    (`Pi03Fusion.descendingRows`).
  - `lemma_3_5_nested_cuts`: strictly nested cuts with predecessor steps from bounded traces
    (`Pi03Fusion.nestedCuts`).

* **Section 4** (selected transfer steps from block targets to single moves):
  - `lemma_4_3_separated_restarts`: soundness of separated restarts
    (`BlockReturn.separated_restart_sound`).
  - `lemma_4_4_two_choices`: parity projection from a two-copy positional strategy to two
    candidate moves per vertex (`BlockReturn.project_two_choices`).
  - `lemma_4_6_losing_loops`: eliminating losing self-loops via the one-player chain test
    (`BlockReturn.fix_losing_loops`).
  - `chain_test_of_components`: chain test for unions of positional prefix-independent
    components (`BlockReturn.forwardTest_of_components`).

* **Section 5 & Appendix B** (`Σ⁰₄`-completeness and binary minimality):
  - `proposition_5_1_sigma04_upper`: `WExists` is always `Σ⁰₄`.
  - `lemma_5_2_matrix_complete`: `MatrixSet` is `Σ⁰₄`-complete.
  - `lemma_5_3_unimodal_block`: zero-error unimodal block bound for `a^ΔA c^ΔC b^ΔB`.
  - `theorem_5_4_three_letter`: `Σ⁰₄`-completeness and uniform positionality over 3 letters (`W_3`).
  - `proposition_5_5_binary_pi03`: collapse of `WExists` to `Π⁰₃` over `≤ 2` letters.
  - `proposition_5_7_unit_update`: `Σ⁰₄`-completeness and uniform positionality for unit updates.

* **Section 6** (opponent memory bounds on finite arenas):
  - `proposition_6_1_adam_memory`: Adam needs infinite memory for a 2-coordinate disjunction.
  - `proposition_6_2_three_letter_memory`: Adam needs infinite memory for `W_3`.
-/

@[expose] public section

universe u w_u v

namespace PositionalUnions

/-! ### Corollary 1.2 & Appendix A: Direct finite-list proof for integer scores -/

abbrev lemma_A_1_strategy_compression := @min_history_strategy_compression

abbrev lemma_A_3_slice_gluing := @FiniteList.slicesClose

abbrev theorem_A_4_graph_universality := @FiniteList.graph_universality

abbrev corollary_1_2_positionality := @FiniteList.positionality

abbrev corollary_A_5_finite_disjunction := @FiniteList.finite_disjunction_positionality

abbrev corollary_A_6_cardinal_universal := @FiniteList.cardinal_universal

/-! ### Section 3: Path and cut lemmas for general Π⁰₃ fusion -/

abbrev lemma_3_3_splice := @Pi03Fusion.splice

abbrev lemma_3_4_descending_rows := @Pi03Fusion.descendingRows

abbrev lemma_3_5_nested_cuts := @Pi03Fusion.nestedCuts

/-! ### Section 4: Transfer lemmas from block targets to single moves -/

abbrev lemma_4_3_separated_restarts := @BlockReturn.separated_restart_sound

abbrev lemma_4_4_two_choices := @BlockReturn.project_two_choices

abbrev lemma_4_6_losing_loops := @BlockReturn.fix_losing_loops

abbrev chain_test_of_components := @BlockReturn.forwardTest_of_components

/-! ### Section 5 & Appendix B: Borel completeness and binary minimality -/

abbrev proposition_5_1_sigma04_upper := @WExists_isSigma04

abbrev lemma_5_2_matrix_complete := @matrixSet_isSigma04Complete

abbrev lemma_5_3_unimodal_block := @acbBlockWord_take_weight_ge

abbrev theorem_5_4_three_letter := @threeLetter_completeness_and_positionality

abbrev proposition_5_5_binary_pi03 := @twoLetter_WExists_isPi03

abbrev proposition_5_7_unit_update := @topological_completeness_and_positionality

/-! ### Section 6: Opponent memory bounds on finite arenas -/

abbrev proposition_6_1_adam_memory := @adam_infinite_memory_lower_bound

abbrev proposition_6_2_three_letter_memory := @ThreeLetterMemory.infinite_memory

end PositionalUnions
