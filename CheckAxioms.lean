import PositionalUnions

/-!
# Axiom Verification

Run `lake env lean CheckAxioms.lean` after `lake build` to check the axiom
dependencies of every exported theorem.
-/

open PositionalUnions

/-- info: 'PositionalUnions.lemma_A_1_strategy_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_A_1_strategy_compression

/-- info: 'PositionalUnions.lemma_A_3_slice_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_A_3_slice_gluing

/-- info: 'PositionalUnions.theorem_A_4_graph_universality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_A_4_graph_universality

/-- info: 'PositionalUnions.corollary_1_2_positionality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corollary_1_2_positionality

/-- info: 'PositionalUnions.corollary_A_5_finite_disjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corollary_A_5_finite_disjunction

/-- info: 'PositionalUnions.corollary_A_6_cardinal_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corollary_A_6_cardinal_universal

/-- info: 'PositionalUnions.lemma_3_3_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_3_3_splice

/-- info: 'PositionalUnions.lemma_3_4_descending_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_3_4_descending_rows

/-- info: 'PositionalUnions.lemma_3_5_nested_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_3_5_nested_cuts

/-- info: 'PositionalUnions.lemma_4_3_separated_restarts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_4_3_separated_restarts

/-- info: 'PositionalUnions.lemma_4_4_two_choices' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lemma_4_4_two_choices

/-- info: 'PositionalUnions.lemma_4_6_losing_loops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_4_6_losing_loops

/-- info: 'PositionalUnions.chain_test_of_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_test_of_components

/-- info: 'PositionalUnions.proposition_5_1_sigma04_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition_5_1_sigma04_upper

/-- info: 'PositionalUnions.lemma_5_2_matrix_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_5_2_matrix_complete

/-- info: 'PositionalUnions.lemma_5_3_unimodal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemma_5_3_unimodal_block

/-- info: 'PositionalUnions.theorem_5_4_three_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_5_4_three_letter

/-- info: 'PositionalUnions.proposition_5_5_binary_pi03' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition_5_5_binary_pi03

/-- info: 'PositionalUnions.proposition_5_7_unit_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition_5_7_unit_update

/-- info: 'PositionalUnions.proposition_6_1_adam_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition_6_1_adam_memory

/-- info: 'PositionalUnions.proposition_6_2_three_letter_memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition_6_2_three_letter_memory
