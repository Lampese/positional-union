module

public import PositionalUnions.FiniteListPositionality
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Constructions

/-!
# Borel Complexity and `Σ⁰₄`-Completeness (Section 5 and Appendix B)

This module formalizes the Borel complexity and completeness results:
* Standard low-level Borel classes `IsPi01`, `IsSigma02`, `IsPi03`, `IsSigma04`,
  and `IsSigma04Complete` under continuous reductions from Baire space `ℕ → ℕ`.
* Proposition 5.1 (`WExists_isSigma04`): for every discrete alphabet `C` and countable
  weight family `w : ℕ → C → ℤ`, `{a : ℕ → C | WExists w a}` is `Σ⁰₄`.
* Lemma 5.2 (`matrixSet_isSigma04Complete`): the matrix divergence set
  `MatrixSet = {x : ℕ × ℕ → ℕ | ∃ i, x(i, n) → ∞}` is `Σ⁰₄`-complete.
* Proposition 5.7 (`unitReduce_continuous`, `unitReduce_preimage`): the unit-update
  alphabet `UnitLabel = {0} ∪ {+e_i, -e_i | i ∈ ℕ}` and continuous stage-by-stage
  reduction `unitReduce : (ℕ × ℕ → ℕ) → (ℕ → UnitLabel)`.
* Proposition 5.7 (`topological_completeness_and_positionality`): over the countably infinite
  discrete alphabet `UnitLabel`, `W_∃` is `Σ⁰₄`-complete and uniformly positional for Eve
  on every set-sized arena.
* Theorem 5.4 and Corollary 1.2 (`threeLetter_completeness_and_positionality`):
  over `ThreeLabel = {a, b, c}` with quadratic weights `w_j(a) = (j+1)²`,
  `w_j(b) = -2(j+1)`, `w_j(c) = 1`, `W_∃` is already `Σ⁰₄`-complete and uniformly
  positional for Eve on every set-sized arena.
-/

@[expose] public section

universe u w_u v

namespace PositionalUnions

/-! ### Discrete topology on `ℕ` and finite-dependency continuity on product spaces -/

section DiscreteProduct

/-- Continuity on a product of discrete spaces into a discrete space via local finite
coordinate dependency. -/
theorem continuous_of_depends_finset {I Z Y : Type*}
    [TopologicalSpace Z] [DiscreteTopology Z]
    [TopologicalSpace Y] [DiscreteTopology Y]
    {g : (I → Z) → Y}
    (hdep : ∀ x : I → Z, ∃ S : Finset I, ∀ x' : I → Z, (∀ i ∈ S, x' i = x i) → g x' = g x) :
    Continuous g := by
  rw [continuous_discrete_rng]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨S, hS⟩ := hdep x
  have hopen : IsOpen {x' : I → Z | ∀ i ∈ S, x' i = x i} := by
    have hset : {x' : I → Z | ∀ i ∈ S, x' i = x i} =
        ⋂ i ∈ S, (fun x' : I → Z => x' i) ⁻¹' {x i} := by
      ext x'; simp
    rw [hset]
    exact isOpen_biInter_finset fun i _ => (isOpen_discrete {x i}).preimage (continuous_apply i)
  exact Filter.mem_of_superset (hopen.mem_nhds fun _ _ => rfl) fun x' hx' => by
    change g x' = y
    rw [hS x' hx']
    exact hx

/-- Every open neighborhood of `z` in Baire space `ℕ → ℕ` (with discrete `ℕ`) contains
a prefix cylinder of some length `L`. -/
theorem exists_prefix_subset_of_isOpen {U : Set (ℕ → ℕ)}
    (hU : IsOpen U) {z : ℕ → ℕ} (hz : z ∈ U) :
    ∃ L : ℕ, {z' : ℕ → ℕ | ∀ k < L, z' k = z k} ⊆ U := by
  have hmem : U ∈ nhds z := hU.mem_nhds hz
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hmem
  let S : Finset ℕ := hIfin.toFinset
  let L : ℕ := S.sup id + 1
  refine ⟨L, fun z' hz' => hsub ?_⟩
  intro k hk
  have hkS : k ∈ S := hIfin.mem_toFinset.mpr hk
  have hkle : k ≤ S.sup id := Finset.le_sup (f := id) hkS
  have hkL : k < L := Nat.lt_succ_of_le hkle
  rw [hz' k hkL]
  exact mem_of_mem_nhds (ht k)

end DiscreteProduct

/-! ### Low-level Borel hierarchy classes -/

section BorelHierarchy

/-- `Π⁰₁`: closed sets. -/
def IsPi01 {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsClosed S

/-- `Σ⁰₂`: countable unions of closed sets. -/
def IsSigma02 {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ f : ℕ → Set X, (∀ n, IsPi01 (f n)) ∧ S = ⋃ n, f n

/-- `Π⁰₃`: countable intersections of `Σ⁰₂` sets. -/
def IsPi03 {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ f : ℕ → Set X, (∀ n, IsSigma02 (f n)) ∧ S = ⋂ n, f n

/-- `Σ⁰₄`: countable unions of `Π⁰₃` sets. -/
def IsSigma04 {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ f : ℕ → Set X, (∀ n, IsPi03 (f n)) ∧ S = ⋃ n, f n

/-- `Σ⁰₄`-completeness under continuous (Wadge) reductions from Baire space `ℕ → ℕ`
equipped with the product of the discrete topology on `ℕ`. -/
def IsSigma04Complete {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsSigma04 S ∧
    ∀ D : Set (ℕ → ℕ), IsSigma04 D →
      ∃ f : (ℕ → ℕ) → X, Continuous f ∧ f ⁻¹' S = D

end BorelHierarchy

/-! ### Proposition 5.1: `W_∃` is `Σ⁰₄` for every discrete alphabet -/

section UpperBound

theorem partialSum_depends_range {C : Type v} (w : ℕ → C → ℤ) (i : ℕ) :
    ∀ (n : ℕ) (a b : ℕ → C),
      (∀ k ∈ Finset.range n, b k = a k) →
      partialSum w b i n = partialSum w a i n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    rw [partialSum_succ, partialSum_succ]
    have h1 : partialSum w b i n = partialSum w a i n :=
      partialSum_depends_range w i n a b fun k hk =>
        h k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have h2 : b n = a n := h n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [h1, h2]

/-- Proposition 5.1: For every discrete alphabet `C` and countable weight family
`w : ℕ → C → ℤ`, the objective `{a : ℕ → C | WExists w a}` is `Σ⁰₄`. -/
theorem WExists_isSigma04 {C : Type v} [TopologicalSpace C] [DiscreteTopology C]
    (w : ℕ → C → ℤ) :
    IsSigma04 {a : ℕ → C | WExists w a} := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  -- For fixed i, B, N, {a | ∀ n ≥ N, B ≤ partialSum w a i n} is closed.
  have hclosed : ∀ i B N : ℕ,
      IsPi01 {a : ℕ → C | ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n} := by
    intro i B N
    have hset : {a : ℕ → C | ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n} =
        ⋂ n : ℕ, ⋂ _ : N ≤ n, (fun a : ℕ → C => partialSum w a i n) ⁻¹'
          {z : ℤ | (B : ℤ) ≤ z} := by
      ext a; simp
    rw [IsPi01, hset]
    refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
    have hcont : Continuous (fun a : ℕ → C => partialSum w a i n) :=
      continuous_of_depends_finset fun a =>
        ⟨Finset.range n, fun b hb => partialSum_depends_range w i n a b hb⟩
    exact (isClosed_discrete {z : ℤ | (B : ℤ) ≤ z}).preimage hcont
  refine ⟨fun i => {a : ℕ → C | TendsToPosInf (partialSum w a i)}, fun i => ?_, ?_⟩
  · refine ⟨fun B => {a : ℕ → C | ∃ N : ℕ, ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n},
      fun B => ?_, ?_⟩
    · refine ⟨fun N => {a : ℕ → C | ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n},
        fun N => hclosed i B N, ?_⟩
      ext a; simp
    · ext a; simp [TendsToPosInf]
  · ext a; simp [WExists]

end UpperBound

/-! ### Lemma 5.2: `Σ⁰₄`-completeness of the matrix divergence set -/

section MatrixCompleteness

/-- The matrix divergence set `M = {x : ℕ × ℕ → ℕ | ∃ i, x(i, n) → ∞}`. -/
def MatrixSet : Set (ℕ × ℕ → ℕ) :=
  {x : ℕ × ℕ → ℕ | ∃ i : ℕ, ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ x (i, n)}

/-- Prefix cylinder in Baire space determined by a finite list `u : List ℕ`. -/
def baireCyl (u : List ℕ) : Set (ℕ → ℕ) :=
  {z : ℕ → ℕ | ∀ (k : ℕ) (hk : k < u.length), z k = u[k]}

/-- Every closed subset `K` of Baire space `ℕ → ℕ` (with discrete `ℕ`) is a countable
intersection of sets `C m`, each depending only on a finite prefix `Finset.range (L m)`. -/
theorem exists_finitePrefix_inter_of_isClosed
    {K : Set (ℕ → ℕ)} (hK : IsClosed K) :
    ∃ (C : ℕ → Set (ℕ → ℕ)) (L : ℕ → ℕ),
      (∀ m z₁ z₂, (∀ k < L m, z₁ k = z₂ k) → (z₁ ∈ C m ↔ z₂ ∈ C m)) ∧
      K = ⋂ m, C m := by
  classical
  have hne : Nonempty (List ℕ) := ⟨[]⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List ℕ)
  let C : ℕ → Set (ℕ → ℕ) := fun m =>
    if Disjoint (baireCyl (enum m)) K then (baireCyl (enum m))ᶜ else Set.univ
  let L : ℕ → ℕ := fun m => (enum m).length
  refine ⟨C, L, fun m z₁ z₂ hagree => ?_, ?_⟩
  · dsimp only [C, L]
    split_ifs
    · simp only [Set.mem_compl_iff, baireCyl, Set.mem_ofPred_eq]
      constructor <;> intro h hall <;> apply h <;> intro k hk
      · rw [hagree k hk]; exact hall k hk
      · rw [← hagree k hk]; exact hall k hk
    · simp
  · ext z
    simp only [Set.mem_iInter]
    constructor
    · intro hz m
      dsimp only [C]
      split_ifs with hdisj
      · exact fun hcyl => Set.disjoint_left.mp hdisj hcyl hz
      · trivial
    · intro hall
      by_contra hnotK
      obtain ⟨N, hN⟩ := exists_prefix_subset_of_isOpen hK.isOpen_compl hnotK
      let u : List ℕ := List.ofFn (fun k : Fin N => z k)
      obtain ⟨m, hm⟩ := henum u
      have hdisj : Disjoint (baireCyl (enum m)) K := by
        rw [Set.disjoint_left]
        intro z' hz' hK'
        have hz'_sub : ∀ k < N, z' k = z k := by
          intro k hk
          have hlen : k < (enum m).length := by rw [hm]; simp [u, hk]
          have h1 := hz' k hlen
          have h2 : (enum m)[k]'hlen = z k := by
            simp only [hm, u, List.getElem_ofFn]
          exact h1.trans h2
        exact hN hz'_sub hK'
      have hm_z := hall m
      dsimp only [C] at hm_z
      simp only [hdisj, ↓reduceIte, Set.mem_compl_iff] at hm_z
      apply hm_z
      intro k hk
      simp only [hm, u, List.getElem_ofFn]

/-- Auxiliary witness tracker for Lemma 5.2: the least `k ≤ s` surviving all `m ≤ s`, or `none`. -/
noncomputable def activeWitness (C : ℕ → ℕ → Set (ℕ → ℕ)) (z : ℕ → ℕ) (s : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ k ≤ s, ∀ m ≤ s, z ∈ C k m then some (Nat.find h) else none

/-- Run-length counter `b(s)` counting consecutive stages with the same active witness. -/
noncomputable def witnessRun (C : ℕ → ℕ → Set (ℕ → ℕ)) (z : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    match activeWitness C z s, activeWitness C z (s + 1) with
    | some k₁, some k₂ => if k₁ = k₂ then witnessRun C z s + 1 else 0
    | _, _ => 0

theorem activeWitness_congr {C : ℕ → ℕ → Set (ℕ → ℕ)} {z₁ z₂ : ℕ → ℕ} {s : ℕ}
    (h : ∀ k ≤ s, ∀ m ≤ s, z₁ ∈ C k m ↔ z₂ ∈ C k m) :
    activeWitness C z₁ s = activeWitness C z₂ s := by
  classical
  have hiff : ∀ k, (k ≤ s ∧ ∀ m ≤ s, z₁ ∈ C k m) ↔ (k ≤ s ∧ ∀ m ≤ s, z₂ ∈ C k m) := by
    intro k
    constructor
    · rintro ⟨hk, hm⟩; exact ⟨hk, fun m hms => (h k hk m hms).mp (hm m hms)⟩
    · rintro ⟨hk, hm⟩; exact ⟨hk, fun m hms => (h k hk m hms).mpr (hm m hms)⟩
  unfold activeWitness
  by_cases h1 : ∃ k ≤ s, ∀ m ≤ s, z₁ ∈ C k m
  · have h2 : ∃ k ≤ s, ∀ m ≤ s, z₂ ∈ C k m := by
      obtain ⟨k, hk, hm⟩ := h1
      exact ⟨k, (hiff k).mp ⟨hk, hm⟩⟩
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Nat.find_min' h1 ((hiff _).mpr (Nat.find_spec h2))
    · exact Nat.find_min' h2 ((hiff _).mp (Nat.find_spec h1))
  · have h2 : ¬ ∃ k ≤ s, ∀ m ≤ s, z₂ ∈ C k m := by
      rintro ⟨k, hk, hm⟩
      exact h1 ⟨k, (hiff k).mpr ⟨hk, hm⟩⟩
    simp only [h1, h2, ↓reduceDIte]

theorem witnessRun_congr {C : ℕ → ℕ → Set (ℕ → ℕ)} {z₁ z₂ : ℕ → ℕ} :
    ∀ s : ℕ, (∀ k ≤ s, ∀ m ≤ s, z₁ ∈ C k m ↔ z₂ ∈ C k m) →
      witnessRun C z₁ s = witnessRun C z₂ s
  | 0, _ => rfl
  | s + 1, h => by
    simp only [witnessRun]
    have hprev : witnessRun C z₁ s = witnessRun C z₂ s :=
      witnessRun_congr s fun k hk m hm => h k (Nat.le_succ_of_le hk) m (Nat.le_succ_of_le hm)
    have ha1 : activeWitness C z₁ s = activeWitness C z₂ s :=
      activeWitness_congr fun k hk m hm => h k (Nat.le_succ_of_le hk) m (Nat.le_succ_of_le hm)
    have ha2 : activeWitness C z₁ (s + 1) = activeWitness C z₂ (s + 1) :=
      activeWitness_congr h
    rw [ha1, ha2, hprev]

theorem witnessRun_tendsToInf {C : ℕ → ℕ → Set (ℕ → ℕ)} {z : ℕ → ℕ}
    (hex : ∃ k : ℕ, ∀ m : ℕ, z ∈ C k m) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ s ≥ N, B ≤ witnessRun C z s := by
  classical
  let kstar : ℕ := Nat.find hex
  have hkstar_spec : ∀ m, z ∈ C kstar m := Nat.find_spec hex
  have hfail : ∀ k < kstar, ∃ m, z ∉ C k m := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot
    exact hnot
  let failM : ℕ → ℕ := fun k => if hk : k < kstar then Classical.choose (hfail k hk) else 0
  let M : ℕ := max kstar ((Finset.range kstar).sup failM)
  have hact_const : ∀ s ≥ M, activeWitness C z s = some kstar := by
    intro s hs
    have hk_le : kstar ≤ s := le_trans (le_max_left _ _) hs
    have hex_s : ∃ k ≤ s, ∀ m ≤ s, z ∈ C k m := ⟨kstar, hk_le, fun m _ => hkstar_spec m⟩
    unfold activeWitness
    simp only [hex_s, ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Nat.find_min' hex_s ⟨hk_le, fun m _ => hkstar_spec m⟩
    · by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec hex_s
      have hfk_lt : Nat.find hex_s < kstar := hlt
      have hmem_range : Nat.find hex_s ∈ Finset.range kstar := Finset.mem_range.mpr hfk_lt
      have hm_le : failM (Nat.find hex_s) ≤ s :=
        le_trans (Finset.le_sup hmem_range) (le_trans (le_max_right _ _) hs)
      have hnot_in : z ∉ C (Nat.find hex_s) (failM (Nat.find hex_s)) := by
        dsimp only [failM]
        simp only [hfk_lt, ↓reduceDIte]
        exact Classical.choose_spec (hfail (Nat.find hex_s) hfk_lt)
      exact hnot_in (hspec.2 _ hm_le)
  have hgrow : ∀ d : ℕ, d ≤ witnessRun C z (M + d) := by
    intro d
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have h1 : activeWitness C z (M + d) = some kstar := hact_const (M + d) (by omega)
      have h2 : activeWitness C z (M + d + 1) = some kstar := hact_const (M + d + 1) (by omega)
      change d + 1 ≤ witnessRun C z (M + d + 1)
      simp only [witnessRun, h1, h2, ↓reduceIte]
      omega
  intro B
  refine ⟨M + B, fun s hs => ?_⟩
  have h := hgrow (s - M)
  have heq : M + (s - M) = s := by omega
  rw [heq] at h
  omega

theorem witnessRun_zero_inf_often {C : ℕ → ℕ → Set (ℕ → ℕ)} {z : ℕ → ℕ}
    (hnone : ∀ k : ℕ, ∃ m : ℕ, z ∉ C k m) :
    ∀ N : ℕ, ∃ s ≥ N, witnessRun C z s = 0 := by
  classical
  intro N
  cases hN : activeWitness C z N with
  | none =>
    cases N with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ N' =>
      refine ⟨N' + 1, le_rfl, ?_⟩
      simp only [witnessRun, hN]
      cases activeWitness C z N' <;> rfl
  | some k₀ =>
    obtain ⟨m₀, hm₀⟩ := hnone k₀
    let T : ℕ := max N m₀
    have hT_ne : activeWitness C z T ≠ some k₀ := by
      intro heq
      unfold activeWitness at heq
      by_cases hex : ∃ k ≤ T, ∀ m ≤ T, z ∈ C k m
      · simp only [hex, ↓reduceDIte] at heq
        have hk_eq : Nat.find hex = k₀ := Option.some.inj heq
        have hspec := Nat.find_spec hex
        rw [hk_eq] at hspec
        exact hm₀ (hspec.2 m₀ (le_max_right N m₀))
      · simp only [hex, ↓reduceDIte] at heq
        exact Option.some_ne_none _ heq.symm
    -- Pick the least d such that activeWitness C z (N + d) ≠ some k₀.
    have hex_d : ∃ d : ℕ, activeWitness C z (N + d) ≠ some k₀ := by
      refine ⟨T - N, ?_⟩
      have hadd : N + (T - N) = T := by omega
      rw [hadd]
      exact hT_ne
    let d := Nat.find hex_d
    have hd_ne : activeWitness C z (N + d) ≠ some k₀ := Nat.find_spec hex_d
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have : activeWitness C z N ≠ some k₀ := by simpa [hd0] using hd_ne
      exact this hN
    have hprev_eq : activeWitness C z (N + (d - 1)) = some k₀ := by
      have hmin := Nat.find_min hex_d (by omega : d - 1 < d)
      exact not_not.mp hmin
    have hsucc_eq : N + (d - 1) + 1 = N + d := by omega
    refine ⟨N + d, by omega, ?_⟩
    rw [← hsucc_eq]
    simp only [witnessRun, hprev_eq]
    cases hcur : activeWitness C z (N + (d - 1) + 1) with
    | none => rfl
    | some k₂ =>
      have hne : k₀ ≠ k₂ := by
        intro heq
        rw [hsucc_eq] at hcur
        exact hd_ne (hcur.trans (congrArg some heq.symm))
      simp [hne]

/-- Lemma 5.2: `MatrixSet` is `Σ⁰₄`-complete under continuous reductions from Baire space. -/
theorem matrixSet_isSigma04Complete :
    IsSigma04Complete MatrixSet := by
  classical
  constructor
  · -- MatrixSet itself is Σ⁰₄.
    refine ⟨fun i => {x : ℕ × ℕ → ℕ | ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ x (i, n)}, fun i => ?_, ?_⟩
    · refine ⟨fun B => {x : ℕ × ℕ → ℕ | ∃ N : ℕ, ∀ n ≥ N, B ≤ x (i, n)}, fun B => ?_, ?_⟩
      · refine ⟨fun N => {x : ℕ × ℕ → ℕ | ∀ n ≥ N, B ≤ x (i, n)}, fun N => ?_, ?_⟩
        · have hset : {x : ℕ × ℕ → ℕ | ∀ n ≥ N, B ≤ x (i, n)} =
              ⋂ n : ℕ, ⋂ _ : N ≤ n,
                (fun x : ℕ × ℕ → ℕ => x (i, n)) ⁻¹' {m : ℕ | B ≤ m} := by
            ext x; simp
          change IsClosed {x : ℕ × ℕ → ℕ | ∀ n ≥ N, B ≤ x (i, n)}
          rw [hset]
          exact isClosed_iInter fun n => isClosed_iInter fun _ =>
            (isClosed_discrete {m : ℕ | B ≤ m}).preimage (continuous_apply (i, n))
        · ext x; simp
      · ext x; simp
    · ext x; simp [MatrixSet]
  · -- Every Σ⁰₄ subset D of Baire space continuously reduces to MatrixSet.
    intro D hD
    obtain ⟨A, hA_pi3, hD_eq⟩ := hD
    let B_set : ℕ → ℕ → Set (ℕ → ℕ) := fun i => Classical.choose (hA_pi3 i)
    have hB_spec : ∀ i, (∀ j, IsSigma02 (B_set i j)) ∧ A i = ⋂ j, B_set i j :=
      fun i => Classical.choose_spec (hA_pi3 i)
    let K_set : ℕ → ℕ → ℕ → Set (ℕ → ℕ) := fun i j => Classical.choose ((hB_spec i).1 j)
    have hK_spec : ∀ i j, (∀ k, IsPi01 (K_set i j k)) ∧ B_set i j = ⋃ k, K_set i j k :=
      fun i j => Classical.choose_spec ((hB_spec i).1 j)
    have hdecomp := fun i j k => exists_finitePrefix_inter_of_isClosed ((hK_spec i j).1 k)
    let C : ℕ → ℕ → ℕ → ℕ → Set (ℕ → ℕ) := fun i j k => Classical.choose (hdecomp i j k)
    let L : ℕ → ℕ → ℕ → ℕ → ℕ := fun i j k =>
      Classical.choose (Classical.choose_spec (hdecomp i j k))
    have hCL_spec : ∀ i j k,
        (∀ m z₁ z₂, (∀ t < L i j k m, z₁ t = z₂ t) → (z₁ ∈ C i j k m ↔ z₂ ∈ C i j k m)) ∧
        K_set i j k = ⋂ m, C i j k m :=
      fun i j k => Classical.choose_spec (Classical.choose_spec (hdecomp i j k))
    let F : (ℕ → ℕ) → (ℕ × ℕ → ℕ) := fun z p =>
      (Finset.range (p.2 + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero p.2))
        (fun j => max j (witnessRun (C p.1 j) z p.2))
    refine ⟨F, ?_, ?_⟩
    · rw [continuous_pi_iff]
      rintro ⟨i, s⟩
      apply continuous_of_depends_finset
      intro z
      let Lmax : ℕ :=
        (Finset.range (s + 1)).sup fun j =>
          (Finset.range (s + 1)).sup fun k =>
            (Finset.range (s + 1)).sup fun m => L i j k m
      refine ⟨Finset.range Lmax, fun z' hagree => ?_⟩
      have hterm : ∀ j ∈ Finset.range (s + 1),
          max j (witnessRun (C i j) z' s) = max j (witnessRun (C i j) z s) := by
        intro j hj_mem
        have hj : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
        congr 1
        apply witnessRun_congr s
        intro k hk m hm
        apply (hCL_spec i j k).1 m z' z
        intro t ht
        have h1 : L i j k m ≤ Lmax := by
          have hk_mem : k ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
          have hm_mem : m ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
          exact le_trans (Finset.le_sup (f := fun m => L i j k m) hm_mem)
            (le_trans (Finset.le_sup (f := fun k => (Finset.range (s + 1)).sup (L i j k)) hk_mem)
              (Finset.le_sup (f := fun j => (Finset.range (s + 1)).sup fun k =>
                (Finset.range (s + 1)).sup (L i j k)) hj_mem))
        exact hagree t (Finset.mem_range.mpr (lt_of_lt_of_le ht h1))
      dsimp only [F]
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro j hj_mem
        rw [← hterm j hj_mem]
        exact Finset.inf'_le _ hj_mem
      · rw [Finset.le_inf'_iff]
        intro j hj_mem
        rw [hterm j hj_mem]
        exact Finset.inf'_le _ hj_mem
    · -- Preimage F ⁻¹' MatrixSet = D.
      ext z
      simp only [Set.mem_preimage, MatrixSet, Set.mem_ofPred_eq, hD_eq, Set.mem_iUnion]
      apply exists_congr
      intro i
      rw [(hB_spec i).2, Set.mem_iInter]
      constructor
      · intro hF j
        rw [(hK_spec i j).2, Set.mem_iUnion]
        by_contra hnone
        push Not at hnone
        have hnone' : ∀ k, ∃ m, z ∉ C i j k m := by
          intro k
          have hk := hnone k
          rw [(hCL_spec i j k).2, Set.mem_iInter] at hk
          push Not at hk
          exact hk
        obtain ⟨N, hN⟩ := hF (j + 1)
        obtain ⟨s, hs, hzero⟩ := witnessRun_zero_inf_often hnone' (max N j)
        have hsN : N ≤ s := le_trans (le_max_left N j) hs
        have hsj : j ≤ s := le_trans (le_max_right N j) hs
        have hbig := hN s hsN
        have hle : F z (i, s) ≤ max j (witnessRun (C i j) z s) :=
          Finset.inf'_le (f := fun j' => max j' (witnessRun (C i j') z s))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hsj))
        rw [hzero] at hle
        omega
      · intro hall B
        have hrun : ∀ j : ℕ, ∃ N : ℕ, ∀ s ≥ N, B ≤ witnessRun (C i j) z s := by
          intro j
          have hj := hall j
          rw [(hK_spec i j).2, Set.mem_iUnion] at hj
          obtain ⟨k, hk⟩ := hj
          rw [(hCL_spec i j k).2, Set.mem_iInter] at hk
          exact witnessRun_tendsToInf ⟨k, hk⟩ B
        let N_of : ℕ → ℕ := fun j => Classical.choose (hrun j)
        have hN_spec : ∀ j s, N_of j ≤ s → B ≤ witnessRun (C i j) z s :=
          fun j => Classical.choose_spec (hrun j)
        let N_all : ℕ := (Finset.range B).sup N_of
        refine ⟨N_all, fun s hs => ?_⟩
        dsimp only [F]
        rw [Finset.le_inf'_iff]
        intro j _
        by_cases hjB : j < B
        · have hjN : N_of j ≤ s :=
            le_trans (Finset.le_sup (f := N_of) (Finset.mem_range.mpr hjB)) hs
          exact le_trans (hN_spec j s hjN) (le_max_right _ _)
        · exact le_trans (by omega : B ≤ j) (le_max_left _ _)

end MatrixCompleteness

/-! ### Unit-update alphabet and continuous stage reduction (Proposition 5.7) -/

section UnitUpdateReduction

/-- The countably infinite unit-update alphabet `C_unit = {0} ∪ {+e_i, -e_i | i ∈ ℕ}`. -/
inductive UnitLabel : Type
  | zero
  | pos (i : ℕ)
  | neg (i : ℕ)
  deriving DecidableEq

/-- `UnitLabel` is countable. -/
instance UnitLabel.instCountable : Countable UnitLabel := by
  let encode : UnitLabel → ℕ
    | .zero => 0
    | .pos i => 2 * i + 1
    | .neg i => 2 * i + 2
  have hinj : Function.Injective encode := by
    intro a b h
    cases a <;> cases b <;> dsimp only [encode] at h
    · rfl
    · omega
    · omega
    · omega
    · congr 1; omega
    · omega
    · omega
    · omega
    · congr 1; omega
  exact hinj.countable

/-- `UnitLabel` is infinite (hence countably infinite). -/
instance UnitLabel.instInfinite : Infinite UnitLabel :=
  Infinite.of_injective UnitLabel.pos fun _ _ h => UnitLabel.pos.inj h

/-- Unit-update weight family `w_j` on `UnitLabel` (Proposition 5.7). -/
def unitWeight (j : ℕ) : UnitLabel → ℤ
  | .zero => 0
  | .pos i => if j = i then 1 else 0
  | .neg i => if j = i then -1 else 0

/-- Previous target value for coordinate `i` entering stage `n`. -/
def prevVal (x : ℕ × ℕ → ℕ) (i n : ℕ) : ℕ :=
  if n = 0 then 0 else if i < n then x (i, n - 1) else 0

/-- Monotone unit-step word moving coordinate `i` from `a` to `b`. -/
def deltaWord (i a b : ℕ) : List UnitLabel :=
  if a ≤ b then List.replicate (b - a) (UnitLabel.pos i)
  else List.replicate (a - b) (UnitLabel.neg i)

/-- Stage `n` word adjusting all coordinates `0, ..., n` and appending `UnitLabel.zero`. -/
def stageWord (x : ℕ × ℕ → ℕ) (n : ℕ) : List UnitLabel :=
  ((List.range (n + 1)).flatMap fun i => deltaWord i (prevVal x i n) (x (i, n))) ++
    [UnitLabel.zero]

theorem stageWord_length_pos (x : ℕ × ℕ → ℕ) (n : ℕ) :
    0 < (stageWord x n).length := by
  simp [stageWord]

theorem stageWord_congr {x₁ x₂ : ℕ × ℕ → ℕ} {n : ℕ}
    (h : ∀ i ≤ n, ∀ m ≤ n, x₁ (i, m) = x₂ (i, m)) :
    stageWord x₁ n = stageWord x₂ n := by
  unfold stageWord
  congr 1
  apply List.flatMap_congr
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have h1 : x₁ (i, n) = x₂ (i, n) := h i hin n le_rfl
  have h2 : prevVal x₁ i n = prevVal x₂ i n := by
    unfold prevVal
    split_ifs with h0 hlt
    · rfl
    · exact h i hin (n - 1) (by omega)
    · rfl
  rw [h1, h2]

theorem listWeight_replicate {C : Type v} (w : ℕ → C → ℤ) (j : ℕ) (k : ℕ) (a : C) :
    listWeight w j (List.replicate k a) = (k : ℤ) * w j a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, listWeight, ih, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul]
    omega

theorem listWeight_deltaWord_self (i a b : ℕ) :
    listWeight unitWeight i (deltaWord i a b) = (b : ℤ) - (a : ℤ) := by
  unfold deltaWord
  split_ifs with h
  · rw [listWeight_replicate]
    simp only [unitWeight, ↓reduceIte, mul_one]
    omega
  · rw [listWeight_replicate]
    simp only [unitWeight, ↓reduceIte]
    omega

theorem listWeight_deltaWord_ne {i j : ℕ} (hne : j ≠ i) (a b : ℕ) :
    listWeight unitWeight j (deltaWord i a b) = 0 := by
  unfold deltaWord
  split_ifs <;> rw [listWeight_replicate] <;> simp [unitWeight, hne]

/-- Monotone prefix bound on `deltaWord`: every prefix of `deltaWord i a b`
keeps coordinate `i` at least `min a b` (starting from `a`), and never changes `j ≠ i`. -/
theorem listWeight_take_deltaWord_self (i a b k : ℕ) :
    (min a b : ℤ) ≤ (a : ℤ) + listWeight unitWeight i ((deltaWord i a b).take k) := by
  unfold deltaWord
  split_ifs with h
  · rw [List.take_replicate, listWeight_replicate]
    simp only [unitWeight, ↓reduceIte, mul_one]
    omega
  · rw [List.take_replicate, listWeight_replicate]
    simp only [unitWeight, ↓reduceIte]
    have hmin : min k (a - b) ≤ a - b := Nat.min_le_right _ _
    omega

theorem listWeight_take_deltaWord_ne {i j : ℕ} (hne : j ≠ i) (a b k : ℕ) :
    listWeight unitWeight j ((deltaWord i a b).take k) = 0 := by
  unfold deltaWord
  split_ifs <;> rw [List.take_replicate, listWeight_replicate] <;> simp [unitWeight, hne]

/-- Helper for `listWeight` of a `flatMap` over a list. -/
theorem listWeight_flatMap {α : Type*} {C : Type v} (w : ℕ → C → ℤ) (j : ℕ)
    (l : List α) (f : α → List C) :
    listWeight w j (l.flatMap f) = (l.map (fun x => listWeight w j (f x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, listWeight_append, ih, List.map_cons, List.sum_cons]

theorem listWeight_stageWord_le (x : ℕ × ℕ → ℕ) (n j : ℕ) (hj : j ≤ n) :
    listWeight unitWeight j (stageWord x n) = (x (j, n) : ℤ) - (prevVal x j n : ℤ) := by
  unfold stageWord
  rw [listWeight_append, listWeight_flatMap]
  have hzero : listWeight unitWeight j [UnitLabel.zero] = 0 := by simp [listWeight, unitWeight]
  rw [hzero, add_zero]
  -- Prove by induction on m that sum over range m of deltaWord weights equals ...
  have hsum : ∀ m : ℕ,
      ((List.range m).map
          fun i => listWeight unitWeight j (deltaWord i (prevVal x i n) (x (i, n)))).sum =
        if j < m then (x (j, n) : ℤ) - (prevVal x j n : ℤ) else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
          List.sum_singleton]
      by_cases hjm : j < m
      · have hjne : j ≠ m := by omega
        have hjlt : j < m + 1 := Nat.lt_succ_of_lt hjm
        simp only [hjm, hjlt, ↓reduceIte, listWeight_deltaWord_ne hjne, add_zero]
      · by_cases hjeq : j = m
        · subst hjeq
          simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, listWeight_deltaWord_self]
        · have hjnot : ¬ j < m + 1 := by omega
          simp only [hjm, hjnot, ↓reduceIte, listWeight_deltaWord_ne hjeq, add_zero]
  rw [hsum (n + 1)]
  simp [Nat.lt_succ_of_le hj]

theorem listWeight_stageWord_gt (x : ℕ × ℕ → ℕ) (n j : ℕ) (hj : n < j) :
    listWeight unitWeight j (stageWord x n) = 0 := by
  unfold stageWord
  rw [listWeight_append, listWeight_flatMap]
  have hzero : listWeight unitWeight j [UnitLabel.zero] = 0 := by simp [listWeight, unitWeight]
  rw [hzero, add_zero]
  have hzero_list : ∀ l : List ℕ, (∀ i ∈ l, j ≠ i) →
      (l.map
        fun i => listWeight unitWeight j (deltaWord i (prevVal x i n) (x (i, n)))).sum = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, listWeight_deltaWord_ne (hl a List.mem_cons_self),
          zero_add, ih (fun i hi => hl i (List.mem_cons_of_mem a hi))]
  exact hzero_list (List.range (n + 1)) fun i hi => by
    have := List.mem_range.mp hi; omega

/-- Take-prefix bound inside `stageWord x n` for coordinate `j ≤ n`. -/
theorem listWeight_take_stageWord_ge (x : ℕ × ℕ → ℕ) (n j k : ℕ) (hj : j ≤ n) :
    (min (prevVal x j n) (x (j, n)) : ℤ) ≤
      (prevVal x j n : ℤ) + listWeight unitWeight j ((stageWord x n).take k) := by
  -- Helper: prefix weight of (l.flatMap f) when at most one element j has nonzero weight.
  have hflat : ∀ (l : List ℕ) (m : ℕ), l.Nodup →
      (∀ i ∈ l, i ≠ j →
        ∀ r, listWeight unitWeight j ((deltaWord i (prevVal x i n) (x (i, n))).take r) = 0) →
      (j ∈ l →
        (min (prevVal x j n) (x (j, n)) : ℤ) ≤
          (prevVal x j n : ℤ) +
            listWeight unitWeight j
              ((l.flatMap fun i => deltaWord i (prevVal x i n) (x (i, n))).take m)) ∧
      (j ∉ l →
        listWeight unitWeight j
          ((l.flatMap fun i => deltaWord i (prevVal x i n) (x (i, n))).take m) = 0) := by
    intro l
    induction l with
    | nil =>
      intro m _ _
      exact ⟨fun h => absurd h List.not_mem_nil, fun _ => by simp⟩
    | cons a l ih =>
      intro m hnod hne
      rw [List.nodup_cons] at hnod
      have hne_tail : ∀ i ∈ l, i ≠ j →
          ∀ r, listWeight unitWeight j ((deltaWord i (prevVal x i n) (x (i, n))).take r) = 0 :=
        fun i hi => hne i (List.mem_cons_of_mem a hi)
      rw [List.flatMap_cons, List.take_append, listWeight_append]
      by_cases haj : a = j
      · subst haj
        have hnotl : a ∉ l := hnod.1
        have htail0 :=
          (ih (m - (deltaWord a (prevVal x a n) (x (a, n))).length) hnod.2 hne_tail).2 hnotl
        refine ⟨fun _ => ?_, fun hnot => absurd List.mem_cons_self hnot⟩
        rw [htail0, add_zero]
        exact listWeight_take_deltaWord_self a (prevVal x a n) (x (a, n)) m
      · have ha0 : listWeight unitWeight j ((deltaWord a (prevVal x a n) (x (a, n))).take m) = 0 :=
          hne a List.mem_cons_self haj m
        rw [ha0, zero_add]
        have hrec := ih (m - (deltaWord a (prevVal x a n) (x (a, n))).length) hnod.2 hne_tail
        refine ⟨fun hmem => ?_, fun hnot => hrec.2 fun hl => hnot (List.mem_cons_of_mem a hl)⟩
        rcases List.mem_cons.mp hmem with rfl | hl
        · exact absurd rfl haj
        · exact hrec.1 hl
  unfold stageWord
  rw [List.take_append, listWeight_append]
  let body := (List.range (n + 1)).flatMap fun i => deltaWord i (prevVal x i n) (x (i, n))
  have hzero_take : listWeight unitWeight j ([UnitLabel.zero].take (k - body.length)) = 0 := by
    cases (k - body.length) with
    | zero => rfl
    | succ r => simp [listWeight, unitWeight]
  rw [hzero_take, add_zero]
  exact (hflat (List.range (n + 1)) k List.nodup_range
    (fun i _ hij r => listWeight_take_deltaWord_ne hij.symm _ _ r)).1
    (List.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Cumulative length of stages `0, ..., n - 1`. -/
def cumLen (x : ℕ × ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cumLen x n + (stageWord x n).length

theorem le_cumLen (x : ℕ × ℕ → ℕ) (n : ℕ) : n ≤ cumLen x n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hpos := stageWord_length_pos x n
    simp only [cumLen]
    omega

theorem cumLen_mono (x : ℕ × ℕ → ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    cumLen x n₁ ≤ cumLen x n₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have h1 := ih (Nat.le_add_right n₁ d)
    rw [Nat.add_succ, cumLen]
    omega

theorem cumLen_congr {x₁ x₂ : ℕ × ℕ → ℕ} :
    ∀ n : ℕ, (∀ i ≤ n, ∀ m ≤ n, x₁ (i, m) = x₂ (i, m)) → cumLen x₁ n = cumLen x₂ n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cumLen]
    have h1 := cumLen_congr n fun i hi m hm => h i (Nat.le_succ_of_le hi) m (Nat.le_succ_of_le hm)
    have h2 := stageWord_congr (n := n) fun i hi m hm =>
      h i (Nat.le_succ_of_le hi) m (Nat.le_succ_of_le hm)
    rw [h1, h2]

/-- The stage index `n` containing global position `t : ℕ`. -/
def stageOf (x : ℕ × ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.find (show ∃ n : ℕ, t < cumLen x (n + 1) from
    ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (le_cumLen x (t + 1))⟩)

theorem stageOf_lt (x : ℕ × ℕ → ℕ) (t : ℕ) : t < cumLen x (stageOf x t + 1) :=
  Nat.find_spec (show ∃ n : ℕ, t < cumLen x (n + 1) from
    ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (le_cumLen x (t + 1))⟩)

theorem stageOf_le_self (x : ℕ × ℕ → ℕ) (t : ℕ) : stageOf x t ≤ t :=
  Nat.find_min' _ (lt_of_lt_of_le (Nat.lt_succ_self t) (le_cumLen x (t + 1)))

theorem cumLen_stageOf_le (x : ℕ × ℕ → ℕ) (t : ℕ) : cumLen x (stageOf x t) ≤ t := by
  unfold stageOf
  cases h : Nat.find (show ∃ n : ℕ, t < cumLen x (n + 1) from
      ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (le_cumLen x (t + 1))⟩) with
  | zero => simp [cumLen]
  | succ n' =>
    have hlt : n' < Nat.find (show ∃ n : ℕ, t < cumLen x (n + 1) from
        ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (le_cumLen x (t + 1))⟩) := by
      rw [h]; exact Nat.lt_succ_self n'
    have hmin := Nat.find_min _ hlt
    omega

theorem stageOf_eq_of_bounds (x : ℕ × ℕ → ℕ) {n t : ℕ}
    (h1 : cumLen x n ≤ t) (h2 : t < cumLen x (n + 1)) :
    stageOf x t = n := by
  apply le_antisymm
  · exact Nat.find_min' _ h2
  · by_contra hlt
    push Not at hlt
    have hle : stageOf x t + 1 ≤ n := hlt
    have hcum := cumLen_mono x hle
    have hst := stageOf_lt x t
    omega

/-- Continuous stage-by-stage reduction `Φ : (ℕ × ℕ → ℕ) → (ℕ → UnitLabel)`. -/
def unitReduce (x : ℕ × ℕ → ℕ) (t : ℕ) : UnitLabel :=
  let n := stageOf x t
  have hlt : t - cumLen x n < (stageWord x n).length := by
    have h1 := cumLen_stageOf_le x t
    have h2 := stageOf_lt x t
    simp only [cumLen] at h2
    dsimp only [n]
    omega
  (stageWord x n)[t - cumLen x n]'hlt

theorem unitReduce_at_stage (x : ℕ × ℕ → ℕ) (n k : ℕ) (hk : k < (stageWord x n).length) :
    unitReduce x (cumLen x n + k) = (stageWord x n)[k]'hk := by
  have hst : stageOf x (cumLen x n + k) = n :=
    stageOf_eq_of_bounds x (Nat.le_add_right _ _) (by simp only [cumLen]; omega)
  dsimp only [unitReduce]
  generalize_proofs hlt
  have hidx : cumLen x n + k - cumLen x (stageOf x (cumLen x n + k)) = k := by rw [hst]; omega
  -- Transport along hst : stageOf x (cumLen x n + k) = n.
  have hlem : ∀ {m : ℕ} (hm : m = n) (i : ℕ) (hi : i = k) (h1 : i < (stageWord x m).length),
      (stageWord x m)[i]'h1 = (stageWord x n)[k]'hk := by
    rintro _ rfl _ rfl _; rfl
  exact hlem hst _ hidx hlt

/-- Partial sum increment over an interval matching a prefix of a list. -/
theorem partialSum_add_eq_take {C : Type v} (w : ℕ → C → ℤ) (a : ℕ → C) (j start : ℕ)
    (l : List C) (ha : ∀ k (hk : k < l.length), a (start + k) = l[k]'hk) :
    ∀ k ≤ l.length,
      partialSum w a j (start + k) = partialSum w a j start + listWeight w j (l.take k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt : k < l.length := Nat.lt_of_succ_le hk
    have htake : l.take (k + 1) = l.take k ++ [l[k]'hlt] := List.take_succ_eq_append_getElem hlt
    rw [← Nat.add_assoc, partialSum_succ, ih (Nat.le_of_succ_le hk), ha k hlt, htake,
        listWeight_append]
    simp only [listWeight, add_zero]
    omega

theorem partialSum_cumLen_add_take (x : ℕ × ℕ → ℕ) (j n k : ℕ) (hk : k ≤ (stageWord x n).length) :
    partialSum unitWeight (unitReduce x) j (cumLen x n + k) =
      partialSum unitWeight (unitReduce x) j (cumLen x n) +
        listWeight unitWeight j ((stageWord x n).take k) :=
  partialSum_add_eq_take unitWeight (unitReduce x) j (cumLen x n) (stageWord x n)
    (fun m hm => unitReduce_at_stage x n m hm) k hk

/-- Partial sum at every stage boundary `cumLen x n`: equals `prevVal x j n`. -/
theorem partialSum_cumLen (x : ℕ × ℕ → ℕ) (j : ℕ) :
    ∀ n : ℕ, partialSum unitWeight (unitReduce x) j (cumLen x n) = (prevVal x j n : ℤ)
  | 0 => by simp [cumLen, prevVal]
  | n + 1 => by
    rw [cumLen, partialSum_cumLen_add_take x j n (stageWord x n).length le_rfl,
        List.take_length, partialSum_cumLen x j n]
    by_cases hj : j ≤ n
    · rw [listWeight_stageWord_le x n j hj]
      have hprev : prevVal x j (n + 1) = x (j, n) := by
        simp [prevVal, Nat.lt_succ_of_le hj]
      rw [hprev]
      omega
    · have hgt : n < j := by omega
      rw [listWeight_stageWord_gt x n j hgt]
      have h1 : prevVal x j n = 0 := by
        unfold prevVal
        split_ifs with h0 hlt
        · rfl
        · omega
        · rfl
      have h2 : prevVal x j (n + 1) = 0 := by
        have hnot : ¬ j < n + 1 := by omega
        simp [prevVal, hnot]
      rw [h1, h2]
      omega

/-- Continuity of `unitReduce` from `(ℕ × ℕ → ℕ)` to `(ℕ → UnitLabel)`. -/
theorem unitReduce_continuous :
    letI : TopologicalSpace UnitLabel := ⊥
    Continuous unitReduce := by
  let _ : TopologicalSpace UnitLabel := ⊥
  have _ : DiscreteTopology UnitLabel := ⟨rfl⟩
  rw [continuous_pi_iff]
  intro t
  apply continuous_of_depends_finset
  intro x
  refine ⟨Finset.range (t + 1) ×ˢ Finset.range (t + 1), fun x' hagree => ?_⟩
  have hxy : ∀ i ≤ t, ∀ m ≤ t, x' (i, m) = x (i, m) := by
    intro i hi m hm
    exact hagree (i, m) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (Nat.lt_succ_of_le hm)⟩)
  have hst_eq : stageOf x' t = stageOf x t := by
    let n := stageOf x t
    have hn_le : n ≤ t := stageOf_le_self x t
    have hc1 : cumLen x' n = cumLen x n :=
      cumLen_congr n fun i hi m hm => hxy i (le_trans hi hn_le) m (le_trans hm hn_le)
    have hsw : stageWord x' n = stageWord x n :=
      stageWord_congr fun i hi m hm => hxy i (le_trans hi hn_le) m (le_trans hm hn_le)
    have hc2 : cumLen x' (n + 1) = cumLen x (n + 1) := by simp only [cumLen, hc1, hsw]
    exact stageOf_eq_of_bounds x' (hc1.symm ▸ cumLen_stageOf_le x t) (hc2.symm ▸ stageOf_lt x t)
  have hn_le : stageOf x t ≤ t := stageOf_le_self x t
  have hc_eq : cumLen x' (stageOf x t) = cumLen x (stageOf x t) :=
    cumLen_congr (stageOf x t) fun i hi m hm => hxy i (le_trans hi hn_le) m (le_trans hm hn_le)
  have hsw_eq : stageWord x' (stageOf x t) = stageWord x (stageOf x t) :=
    stageWord_congr fun i hi m hm => hxy i (le_trans hi hn_le) m (le_trans hm hn_le)
  dsimp only [unitReduce]
  generalize_proofs hlt1 hlt2
  have hlem : ∀ {l₁ l₂ : List UnitLabel} (hl : l₁ = l₂) {i₁ i₂ : ℕ} (hi : i₁ = i₂)
      (h1 : i₁ < l₁.length) (h2 : i₂ < l₂.length), l₁[i₁]'h1 = l₂[i₂]'h2 := by
    rintro _ _ rfl _ _ rfl _ _; rfl
  exact hlem (by rw [hst_eq, hsw_eq]) (by rw [hst_eq, hc_eq]) hlt1 hlt2

/-- Correctness of `unitReduce`: `unitReduce ⁻¹' {a | WExists unitWeight a} = MatrixSet`. -/
theorem unitReduce_preimage :
    unitReduce ⁻¹' {a : ℕ → UnitLabel | WExists unitWeight a} = MatrixSet := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, WExists, MatrixSet]
  apply exists_congr
  intro i
  constructor
  · intro hinf B
    obtain ⟨T, hT⟩ := hinf B
    refine ⟨max i T, fun n hn => ?_⟩
    have hi_le : i ≤ n := le_trans (le_max_left i T) hn
    have hT_le : T ≤ cumLen x (n + 1) :=
      le_trans (le_trans (le_max_right i T) hn) (le_trans (Nat.le_succ n) (le_cumLen x (n + 1)))
    have hbig := hT (cumLen x (n + 1)) hT_le
    rw [partialSum_cumLen x i (n + 1)] at hbig
    have hprev : prevVal x i (n + 1) = x (i, n) := by simp [prevVal, Nat.lt_succ_of_le hi_le]
    rw [hprev] at hbig
    exact Int.ofNat_le.mp hbig
  · intro hmat B
    obtain ⟨N, hN⟩ := hmat B
    let N' : ℕ := max (N + 1) (i + 1)
    refine ⟨cumLen x N', fun t ht => ?_⟩
    let n := stageOf x t
    have hn_ge : N' ≤ n := by
      by_contra hlt
      push Not at hlt
      have hle : n + 1 ≤ N' := hlt
      have h1 := cumLen_mono x hle
      have h2 : t < cumLen x (n + 1) := stageOf_lt x t
      omega
    have hi_lt : i < n := by omega
    have hi_le : i ≤ n := le_of_lt hi_lt
    have hn1_ge : N ≤ n - 1 := by omega
    have hn_ge_N : N ≤ n := by omega
    have hcum_le : cumLen x n ≤ t := cumLen_stageOf_le x t
    have hcum_lt : t < cumLen x (n + 1) := stageOf_lt x t
    let k := t - cumLen x n
    have hk_le : k ≤ (stageWord x n).length := by simp only [cumLen] at hcum_lt; omega
    have ht_eq : cumLen x n + k = t := by omega
    rw [← ht_eq, partialSum_cumLen_add_take x i n k hk_le, partialSum_cumLen x i n]
    have hbound := listWeight_take_stageWord_ge x n i k hi_le
    have hprev : prevVal x i n = x (i, n - 1) := by
      have hn0 : n ≠ 0 := by omega
      simp [prevVal, hn0, hi_lt]
    rw [hprev] at hbound ⊢
    have h1 : B ≤ x (i, n - 1) := hN (n - 1) hn1_ge
    have h2 : B ≤ x (i, n) := hN n hn_ge_N
    have hmin : (B : ℤ) ≤ (min (x (i, n - 1)) (x (i, n)) : ℤ) := by omega
    exact le_trans hmin hbound

end UnitUpdateReduction

/-! ### Proposition 5.7: `Σ⁰₄`-completeness and uniform positionality of unit-update `W_∃` -/

/-- Proposition 5.7 (Unit-update `Σ⁰₄`-completeness and uniform positionality):
Over the countably infinite discrete alphabet `UnitLabel`, the countable disjunction
`W_∃ = {a | ∃ i, S_i^a(n) → +∞}` of unit-update sum-to-infinity objectives is:
1. `Σ⁰₄`-complete under continuous reductions from Baire space `ℕ → ℕ`, and
2. uniformly positional for Eve on every set-sized arena `A : Arena.{u, w_u, 0} UnitLabel`. -/
theorem topological_completeness_and_positionality :
    letI : TopologicalSpace UnitLabel := ⊥
    Countable UnitLabel ∧ Infinite UnitLabel ∧
      IsSigma04Complete {a : ℕ → UnitLabel | WExists unitWeight a} ∧
      ∀ (A : Arena.{u, w_u, 0} UnitLabel), UniformlyPositionalOn A (WExists unitWeight) := by
  let _ : TopologicalSpace UnitLabel := ⊥
  have _ : DiscreteTopology UnitLabel := ⟨rfl⟩
  refine ⟨inferInstance, inferInstance, ?_, fun A => FiniteList.positionality unitWeight A⟩
  refine ⟨WExists_isSigma04 unitWeight, fun D hD => ?_⟩
  obtain ⟨f, hf_cont, hf_pre⟩ := matrixSet_isSigma04Complete.2 D hD
  refine ⟨unitReduce ∘ f, unitReduce_continuous.comp hf_cont, ?_⟩
  rw [Set.preimage_comp, unitReduce_preimage, hf_pre]

/-! ### Three-letter finite alphabet `Σ⁰₄`-completeness and positionality -/

section ThreeLetterReduction

/-- The three-letter finite alphabet `C₃ = {a, b, c}`. -/
inductive ThreeLabel : Type
  | a
  | b
  | c
  deriving DecidableEq

instance ThreeLabel.instFintype : Fintype ThreeLabel where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

theorem ThreeLabel.card_eq_three : Fintype.card ThreeLabel = 3 := rfl

/-- Quadratic weight family on `ThreeLabel`: for 0-indexed coordinate `j` (representing
index `j + 1 ≥ 1`), `w_j(a) = (j + 1)²`, `w_j(b) = -2(j + 1)`, `w_j(c) = 1`. -/
def threeWeight (j : ℕ) : ThreeLabel → ℤ
  | .a => ((j + 1 : ℕ) : ℤ) ^ 2
  | .b => -2 * ((j + 1 : ℕ) : ℤ)
  | .c => 1

/-- Count occurrences of a letter in a word over `ThreeLabel`. -/
def countThree (x : ThreeLabel) : List ThreeLabel → ℕ
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countThree x ys

theorem countThree_append (x : ThreeLabel) (l₁ l₂ : List ThreeLabel) :
    countThree x (l₁ ++ l₂) = countThree x l₁ + countThree x l₂ := by
  induction l₁ with
  | nil => simp [countThree]
  | cons y ys ih => simp [countThree, ih, Nat.add_assoc]

theorem countThree_replicate (x y : ThreeLabel) (k : ℕ) :
    countThree x (List.replicate k y) = if y = x then k else 0 := by
  induction k with
  | zero => simp [countThree]
  | succ k ih =>
    rw [List.replicate_succ, countThree, ih]
    split_ifs <;> omega

theorem countThree_take_le (x : ThreeLabel) :
    ∀ (l : List ThreeLabel) (k : ℕ), countThree x (l.take k) ≤ countThree x l
  | [], _ => by simp [countThree]
  | _ :: _, 0 => by simp [countThree]
  | y :: ys, k + 1 => by
    simp only [List.take_succ_cons, countThree]
    exact Nat.add_le_add_left (countThree_take_le x ys k) _

theorem length_eq_countThree (l : List ThreeLabel) :
    l.length = countThree .a l + countThree .b l + countThree .c l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    cases y <;> simp [countThree] <;> omega

theorem listWeight_threeWeight (j : ℕ) (l : List ThreeLabel) :
    listWeight threeWeight j l =
      ((j + 1 : ℕ) : ℤ) ^ 2 * (countThree .a l : ℤ)
        - 2 * ((j + 1 : ℕ) : ℤ) * (countThree .b l : ℤ)
        + (countThree .c l : ℤ) := by
  induction l with
  | nil => simp [listWeight, countThree]
  | cons y ys ih =>
    cases y
    · simp only [listWeight, threeWeight, countThree, ↓reduceIte, reduceCtorEq, ih,
        Nat.zero_add, Int.natCast_add, Int.natCast_one]
      have h1 : (((j : ℤ) + 1) ^ 2) * (1 + (countThree .a ys : ℤ)) =
          ((j : ℤ) + 1) ^ 2 + ((j : ℤ) + 1) ^ 2 * (countThree .a ys : ℤ) := by
        rw [Int.mul_add, Int.mul_one]
      rw [h1]
      omega
    · simp only [listWeight, threeWeight, countThree, ↓reduceIte, reduceCtorEq, ih,
        Nat.zero_add, Int.natCast_add, Int.natCast_one]
      have h1 : (2 * ((j : ℤ) + 1)) * (1 + (countThree .b ys : ℤ)) =
          2 * ((j : ℤ) + 1) + 2 * ((j : ℤ) + 1) * (countThree .b ys : ℤ) := by
        rw [Int.mul_add, Int.mul_one]
      rw [h1]
      omega
    · simp only [listWeight, threeWeight, countThree, ↓reduceIte, reduceCtorEq, ih,
        Nat.zero_add, Int.natCast_add, Int.natCast_one]
      omega

/-- Exact linear weight of cumulative letter counts `(A, B, C)` at coordinate `j`. -/
def tripleWeight (j : ℕ) (p : ℕ × ℕ × ℕ) : ℤ :=
  ((j + 1 : ℕ) : ℤ) ^ 2 * (p.1 : ℤ)
    - 2 * ((j + 1 : ℕ) : ℤ) * (p.2.1 : ℤ)
    + (p.2.2 : ℤ)

/-- Unimodal block word `a^{dA} c^{dC} b^{dB}`: for every coordinate `j`, weights of `a` and `c`
are positive and the weight of `b` is negative, so every prefix stays at least the minimum of
its two endpoints with zero error. -/
def acbBlockWord (dA dB dC : ℕ) : List ThreeLabel :=
  List.replicate dA .a ++ List.replicate dC .c ++ List.replicate dB .b

theorem countThree_acbBlockWord_a (dA dB dC : ℕ) :
    countThree .a (acbBlockWord dA dB dC) = dA := by
  simp [acbBlockWord, countThree_append, countThree_replicate]

theorem countThree_acbBlockWord_b (dA dB dC : ℕ) :
    countThree .b (acbBlockWord dA dB dC) = dB := by
  simp [acbBlockWord, countThree_append, countThree_replicate]

theorem countThree_acbBlockWord_c (dA dB dC : ℕ) :
    countThree .c (acbBlockWord dA dB dC) = dC := by
  simp [acbBlockWord, countThree_append, countThree_replicate]

theorem acbBlockWord_length (dA dB dC : ℕ) :
    (acbBlockWord dA dB dC).length = dA + dC + dB := by
  simp [acbBlockWord]; omega

/-- Zero-error unimodal prefix bound: along every prefix of `acbBlockWord dA dB dC`,
the `j`-th cumulative weight stays at least `min(S_start, S_end)`. -/
theorem acbBlockWord_take_weight_ge (j A B C dA dB dC k : ℕ) :
    min (tripleWeight j (A, B, C)) (tripleWeight j (A + dA, B + dB, C + dC)) ≤
      tripleWeight j (A, B, C) + listWeight threeWeight j ((acbBlockWord dA dB dC).take k) := by
  let M : ℤ := ((j + 1 : ℕ) : ℤ)
  let S₀ : ℤ := tripleWeight j (A, B, C)
  let S₁ : ℤ := tripleWeight j (A + dA, B + dB, C + dC)
  let ac : List ThreeLabel := List.replicate dA .a ++ List.replicate dC .c
  have hM_nonneg : (0 : ℤ) ≤ M := Int.natCast_nonneg _
  have hM2_nonneg : (0 : ℤ) ≤ M ^ 2 := by
    rw [sq]; exact Int.mul_nonneg hM_nonneg hM_nonneg
  have hac_len : ac.length = dA + dC := by simp [ac]
  by_cases hk : k ≤ dA + dC
  · have htake : (acbBlockWord dA dB dC).take k = ac.take k := by
      unfold acbBlockWord
      exact List.take_append_of_le_length (by rw [hac_len]; exact hk)
    have hb_zero : countThree .b (ac.take k) = 0 := by
      have hle := countThree_take_le .b ac k
      have hac_b : countThree .b ac = 0 := by
        simp [ac, countThree_append, countThree_replicate]
      omega
    have hlw : listWeight threeWeight j ((acbBlockWord dA dB dC).take k) =
        M ^ 2 * (countThree .a (ac.take k) : ℤ) + (countThree .c (ac.take k) : ℤ) := by
      rw [htake, listWeight_threeWeight, hb_zero]
      change M ^ 2 * _ - 2 * M * (0 : ℤ) + _ = _
      omega
    have hnonneg : (0 : ℤ) ≤ listWeight threeWeight j ((acbBlockWord dA dB dC).take k) := by
      rw [hlw]
      have h1 : (0 : ℤ) ≤ M ^ 2 * (countThree .a (ac.take k) : ℤ) :=
        Int.mul_nonneg hM2_nonneg (Int.natCast_nonneg _)
      have h2 : (0 : ℤ) ≤ (countThree .c (ac.take k) : ℤ) := Int.natCast_nonneg _
      omega
    have hmin : min S₀ S₁ ≤ S₀ := min_le_left S₀ S₁
    change min S₀ S₁ ≤ S₀ + listWeight threeWeight j ((acbBlockWord dA dB dC).take k)
    omega
  · have htake : (acbBlockWord dA dB dC).take k =
        ac ++ (List.replicate dB .b).take (k - (dA + dC)) := by
      unfold acbBlockWord
      rw [List.take_append, List.take_of_length_le (by rw [hac_len]; omega), hac_len]
    have ha : countThree .a ((acbBlockWord dA dB dC).take k) = dA := by
      rw [htake, countThree_append]
      have h1 : countThree .a ac = dA := by simp [ac, countThree_append, countThree_replicate]
      have h2 : countThree .a ((List.replicate dB .b).take (k - (dA + dC))) = 0 := by
        have hle := countThree_take_le .a (List.replicate dB .b) (k - (dA + dC))
        rw [countThree_replicate] at hle
        exact Nat.eq_zero_of_le_zero (by simpa using hle)
      omega
    have hc : countThree .c ((acbBlockWord dA dB dC).take k) = dC := by
      rw [htake, countThree_append]
      have h1 : countThree .c ac = dC := by simp [ac, countThree_append, countThree_replicate]
      have h2 : countThree .c ((List.replicate dB .b).take (k - (dA + dC))) = 0 := by
        have hle := countThree_take_le .c (List.replicate dB .b) (k - (dA + dC))
        rw [countThree_replicate] at hle
        exact Nat.eq_zero_of_le_zero (by simpa using hle)
      omega
    have hb_le : countThree .b ((acbBlockWord dA dB dC).take k) ≤ dB := by
      have hle := countThree_take_le .b (acbBlockWord dA dB dC) k
      rwa [countThree_acbBlockWord_b] at hle
    have hlw := listWeight_threeWeight j ((acbBlockWord dA dB dC).take k)
    rw [ha, hc] at hlw
    have hdiff : S₁ - S₀ = M ^ 2 * (dA : ℤ) - 2 * M * (dB : ℤ) + (dC : ℤ) := by
      dsimp only [S₁, S₀, M, tripleWeight]
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add]
      omega
    have hbZ : (countThree .b ((acbBlockWord dA dB dC).take k) : ℤ) ≤ (dB : ℤ) :=
      Int.ofNat_le.mpr hb_le
    have hmul : (2 * M) * (countThree .b ((acbBlockWord dA dB dC).take k) : ℤ) ≤
        (2 * M) * (dB : ℤ) :=
      Int.mul_le_mul_of_nonneg_left hbZ (by omega)
    have hmin : min S₀ S₁ ≤ S₁ := min_le_right S₀ S₁
    change min S₀ S₁ ≤ S₀ + listWeight threeWeight j ((acbBlockWord dA dB dC).take k)
    change listWeight threeWeight j ((acbBlockWord dA dB dC).take k) =
      M ^ 2 * (dA : ℤ) - 2 * M * (countThree .b ((acbBlockWord dA dB dC).take k) : ℤ) + (dC : ℤ)
      at hlw
    omega

/-- Cumulative `(a, b, c)` target counts after `m` endpoints in the three-letter reduction. -/
def threeTriple (x : ℕ × ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | m + 1 =>
    let p := threeTriple x m
    let q := Nat.unpair m
    let t := max (max (p.1 + 1) p.2.1) (max p.2.2 (m + 1))
    (t, (q.1 + 1) * t, (q.1 + 1) ^ 2 * t + x q)

theorem threeTriple_fst_lt (x : ℕ × ℕ → ℕ) (m : ℕ) :
    (threeTriple x m).1 < (threeTriple x (m + 1)).1 := by
  simp only [threeTriple]
  omega

theorem threeTriple_snd_le (x : ℕ × ℕ → ℕ) (m : ℕ) :
    (threeTriple x m).2.1 ≤ (threeTriple x (m + 1)).2.1 := by
  simp only [threeTriple]
  let p := threeTriple x m
  let q := Nat.unpair m
  let t := max (max (p.1 + 1) p.2.1) (max p.2.2 (m + 1))
  have h1 : p.2.1 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : t ≤ (q.1 + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos _)
  exact le_trans h1 h2

theorem threeTriple_thd_le (x : ℕ × ℕ → ℕ) (m : ℕ) :
    (threeTriple x m).2.2 ≤ (threeTriple x (m + 1)).2.2 := by
  simp only [threeTriple]
  let p := threeTriple x m
  let q := Nat.unpair m
  let t := max (max (p.1 + 1) p.2.1) (max p.2.2 (m + 1))
  have h1 : p.2.2 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : 1 ≤ (q.1 + 1) ^ 2 := Nat.one_le_pow 2 (q.1 + 1) (Nat.succ_pos _)
  have h3 : t ≤ (q.1 + 1) ^ 2 * t := Nat.le_mul_of_pos_left t h2
  exact le_trans h1 (le_trans h3 (Nat.le_add_right _ _))

theorem threeTriple_congr {x₁ x₂ : ℕ × ℕ → ℕ} :
    ∀ m : ℕ, (∀ i ≤ m, ∀ n ≤ m, x₁ (i, n) = x₂ (i, n)) →
      threeTriple x₁ m = threeTriple x₂ m
  | 0, _ => rfl
  | m + 1, h => by
    have ih : threeTriple x₁ m = threeTriple x₂ m :=
      threeTriple_congr m fun i hi n hn =>
        h i (Nat.le_succ_of_le hi) n (Nat.le_succ_of_le hn)
    have hq : x₁ (Nat.unpair m) = x₂ (Nat.unpair m) := by
      have h1 : (Nat.unpair m).1 ≤ m + 1 := Nat.le_succ_of_le (Nat.unpair_left_le m)
      have h2 : (Nat.unpair m).2 ≤ m + 1 := Nat.le_succ_of_le (Nat.unpair_right_le m)
      exact h (Nat.unpair m).1 h1 (Nat.unpair m).2 h2
    simp only [threeTriple, ih, hq]

/-- Key quadratic identity at endpoint `m + 1`:
`tripleWeight j (t, (i+1)t, (i+1)²t + x(i,n)) = t · ((i+1) - (j+1))² + x(i,n)`. -/
theorem tripleWeight_succ (x : ℕ × ℕ → ℕ) (j m : ℕ) :
    let p := threeTriple x m
    let q := Nat.unpair m
    let t := max (max (p.1 + 1) p.2.1) (max p.2.2 (m + 1))
    tripleWeight j (threeTriple x (m + 1)) =
      (t : ℤ) * (((q.1 + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) ^ 2 + (x q : ℤ) := by
  dsimp only [tripleWeight, threeTriple]
  let p := threeTriple x m
  let q := Nat.unpair m
  let t : ℕ := max (max (p.1 + 1) p.2.1) (max p.2.2 (m + 1))
  let I : ℤ := ((q.1 + 1 : ℕ) : ℤ)
  let J : ℤ := ((j + 1 : ℕ) : ℤ)
  change J ^ 2 * (t : ℤ) - 2 * J * ((q.1 + 1) * t : ℕ) + (((q.1 + 1) ^ 2 * t + x q : ℕ) : ℤ) =
    (t : ℤ) * (I - J) ^ 2 + (x q : ℤ)
  rw [Int.natCast_mul (q.1 + 1) t, Int.natCast_add ((q.1 + 1) ^ 2 * t) (x q),
      Int.natCast_mul ((q.1 + 1) ^ 2) t, Int.natCast_pow (q.1 + 1) 2]
  change J ^ 2 * (t : ℤ) - 2 * J * (I * (t : ℤ)) + (I ^ 2 * (t : ℤ) + (x q : ℤ)) =
    (t : ℤ) * (I - J) ^ 2 + (x q : ℤ)
  have hsq : (I - J) ^ 2 = I ^ 2 - 2 * I * J + J ^ 2 := by
    rw [sq, sq, sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm J I]
    have h2 : 2 * I * J = I * J + I * J := by
      rw [Int.mul_assoc]; omega
    omega
  rw [hsq, Int.mul_add, Int.mul_sub]
  have h1 : (t : ℤ) * I ^ 2 = I ^ 2 * (t : ℤ) := Int.mul_comm _ _
  have h2 : (t : ℤ) * J ^ 2 = J ^ 2 * (t : ℤ) := Int.mul_comm _ _
  have h3 : (t : ℤ) * (2 * I * J) = 2 * J * (I * (t : ℤ)) := by
    rw [Int.mul_comm (t : ℤ) (2 * I * J)]
    rw [Int.mul_assoc (2 * I) J (t : ℤ), Int.mul_comm J (t : ℤ)]
    rw [Int.mul_assoc 2 I ((t : ℤ) * J)]
    rw [Int.mul_assoc 2 J (I * (t : ℤ))]
    congr 1
    rw [← Int.mul_assoc I (t : ℤ) J, Int.mul_comm (I * (t : ℤ)) J]
  rw [h1, h2, h3]
  omega

theorem tripleWeight_succ_eq (x : ℕ × ℕ → ℕ) (j m : ℕ) (heq : (Nat.unpair m).1 = j) :
    tripleWeight j (threeTriple x (m + 1)) = (x (j, (Nat.unpair m).2) : ℤ) := by
  have h := tripleWeight_succ x j m
  dsimp only at h
  rw [h, heq, sub_self]
  have hpair : (j, (Nat.unpair m).2) = Nat.unpair m := by
    rw [← heq]
  rw [hpair]
  simp

theorem tripleWeight_succ_ne_ge (x : ℕ × ℕ → ℕ) (j m : ℕ) (hne : (Nat.unpair m).1 ≠ j) :
    ((m + 1 : ℕ) : ℤ) ≤ tripleWeight j (threeTriple x (m + 1)) := by
  have h := tripleWeight_succ x j m
  dsimp only at h
  rw [h]
  let p := threeTriple x m
  let q := Nat.unpair m
  let t := max (max (p.1 + 1) p.2.1) (max p.2.2 (m + 1))
  let d : ℤ := ((q.1 + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)
  have ht : m + 1 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd_cases : d ≤ -1 ∨ 1 ≤ d := by
    have hq_ne : q.1 ≠ j := hne
    dsimp only [d]
    omega
  have hsq : (1 : ℤ) ≤ d ^ 2 := by
    rw [sq]
    rcases hd_cases with hneg | hpos
    · have hnd : (1 : ℤ) ≤ -d := by omega
      have hmul : (1 : ℤ) * 1 ≤ (-d) * (-d) := Int.mul_le_mul hnd hnd (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.one_mul] at hmul
      exact hmul
    · have hmul : (1 : ℤ) * 1 ≤ d * d := Int.mul_le_mul hpos hpos (by omega) (by omega)
      rw [Int.one_mul] at hmul
      exact hmul
  have hmul : (t : ℤ) ≤ (t : ℤ) * d ^ 2 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hsq (Int.natCast_nonneg t)
    rw [Int.mul_one] at h1
    exact h1
  have htZ : ((m + 1 : ℕ) : ℤ) ≤ (t : ℤ) := Int.ofNat_le.mpr ht
  have hxZ : (0 : ℤ) ≤ (x q : ℤ) := Int.natCast_nonneg _
  change ((m + 1 : ℕ) : ℤ) ≤ (t : ℤ) * d ^ 2 + (x q : ℤ)
  omega

/-- Segment `m` word in the three-letter reduction (`a^{ΔA} c^{ΔC} b^{ΔB}`). -/
def threeStageWord (x : ℕ × ℕ → ℕ) (m : ℕ) : List ThreeLabel :=
  acbBlockWord
    ((threeTriple x (m + 1)).1 - (threeTriple x m).1)
    ((threeTriple x (m + 1)).2.1 - (threeTriple x m).2.1)
    ((threeTriple x (m + 1)).2.2 - (threeTriple x m).2.2)

theorem threeStageWord_length_pos (x : ℕ × ℕ → ℕ) (m : ℕ) :
    0 < (threeStageWord x m).length := by
  unfold threeStageWord
  rw [acbBlockWord_length]
  have hlt := threeTriple_fst_lt x m
  omega

theorem threeStageWord_congr {x₁ x₂ : ℕ × ℕ → ℕ} {m : ℕ}
    (h : ∀ i ≤ m + 1, ∀ n ≤ m + 1, x₁ (i, n) = x₂ (i, n)) :
    threeStageWord x₁ m = threeStageWord x₂ m := by
  unfold threeStageWord
  have h1 := threeTriple_congr m fun i hi n hn =>
    h i (Nat.le_succ_of_le hi) n (Nat.le_succ_of_le hn)
  have h2 := threeTriple_congr (m + 1) h
  rw [h1, h2]

/-- Cumulative length of stages `0, ..., m - 1` in the three-letter reduction. -/
def threeCumLen (x : ℕ × ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => threeCumLen x m + (threeStageWord x m).length

theorem le_threeCumLen (x : ℕ × ℕ → ℕ) (m : ℕ) : m ≤ threeCumLen x m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hpos := threeStageWord_length_pos x m
    simp only [threeCumLen]
    omega

theorem threeCumLen_mono (x : ℕ × ℕ → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    threeCumLen x m₁ ≤ threeCumLen x m₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have h1 := ih (Nat.le_add_right m₁ d)
    rw [Nat.add_succ, threeCumLen]
    omega

theorem threeCumLen_congr {x₁ x₂ : ℕ × ℕ → ℕ} :
    ∀ m : ℕ, (∀ i ≤ m, ∀ n ≤ m, x₁ (i, n) = x₂ (i, n)) →
      threeCumLen x₁ m = threeCumLen x₂ m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [threeCumLen]
    have h1 := threeCumLen_congr m fun i hi n hn =>
      h i (Nat.le_succ_of_le hi) n (Nat.le_succ_of_le hn)
    have h2 := threeStageWord_congr (m := m) h
    rw [h1, h2]

/-- Stage index containing global position `s : ℕ` in the three-letter reduction. -/
def threeStageOf (x : ℕ × ℕ → ℕ) (s : ℕ) : ℕ :=
  Nat.find (show ∃ m : ℕ, s < threeCumLen x (m + 1) from
    ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) (le_threeCumLen x (s + 1))⟩)

theorem threeStageOf_lt (x : ℕ × ℕ → ℕ) (s : ℕ) : s < threeCumLen x (threeStageOf x s + 1) :=
  Nat.find_spec (show ∃ m : ℕ, s < threeCumLen x (m + 1) from
    ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) (le_threeCumLen x (s + 1))⟩)

theorem threeStageOf_le_self (x : ℕ × ℕ → ℕ) (s : ℕ) : threeStageOf x s ≤ s :=
  Nat.find_min' _ (lt_of_lt_of_le (Nat.lt_succ_self s) (le_threeCumLen x (s + 1)))

theorem threeCumLen_threeStageOf_le (x : ℕ × ℕ → ℕ) (s : ℕ) :
    threeCumLen x (threeStageOf x s) ≤ s := by
  unfold threeStageOf
  cases h : Nat.find (show ∃ m : ℕ, s < threeCumLen x (m + 1) from
      ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) (le_threeCumLen x (s + 1))⟩) with
  | zero => simp [threeCumLen]
  | succ m' =>
    have hlt : m' < Nat.find (show ∃ m : ℕ, s < threeCumLen x (m + 1) from
        ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) (le_threeCumLen x (s + 1))⟩) := by
      rw [h]; exact Nat.lt_succ_self m'
    have hmin := Nat.find_min _ hlt
    omega

theorem threeStageOf_eq_of_bounds (x : ℕ × ℕ → ℕ) {m s : ℕ}
    (h1 : threeCumLen x m ≤ s) (h2 : s < threeCumLen x (m + 1)) :
    threeStageOf x s = m := by
  apply le_antisymm
  · exact Nat.find_min' _ h2
  · by_contra hlt
    push Not at hlt
    have hle : threeStageOf x s + 1 ≤ m := hlt
    have hcum := threeCumLen_mono x hle
    have hst := threeStageOf_lt x s
    omega

/-- Continuous reduction `Φ₃ : (ℕ × ℕ → ℕ) → (ℕ → ThreeLabel)` from `MatrixSet`
to the three-letter countable disjunction of sum-to-infinity objectives. -/
def threeReduce (x : ℕ × ℕ → ℕ) (s : ℕ) : ThreeLabel :=
  let m := threeStageOf x s
  have hlt : s - threeCumLen x m < (threeStageWord x m).length := by
    have h1 := threeCumLen_threeStageOf_le x s
    have h2 := threeStageOf_lt x s
    simp only [threeCumLen] at h2
    dsimp only [m]
    omega
  (threeStageWord x m)[s - threeCumLen x m]'hlt

theorem threeReduce_at_stage (x : ℕ × ℕ → ℕ) (m k : ℕ) (hk : k < (threeStageWord x m).length) :
    threeReduce x (threeCumLen x m + k) = (threeStageWord x m)[k]'hk := by
  have hst : threeStageOf x (threeCumLen x m + k) = m :=
    threeStageOf_eq_of_bounds x (Nat.le_add_right _ _) (by simp only [threeCumLen]; omega)
  dsimp only [threeReduce]
  generalize_proofs hlt
  have hidx : threeCumLen x m + k - threeCumLen x (threeStageOf x (threeCumLen x m + k)) = k := by
    rw [hst]; omega
  have hlem : ∀ {m' : ℕ} (hm : m' = m) (i : ℕ) (hi : i = k) (h1 : i < (threeStageWord x m').length),
      (threeStageWord x m')[i]'h1 = (threeStageWord x m)[k]'hk := by
    rintro _ rfl _ rfl _; rfl
  exact hlem hst _ hidx hlt

theorem partialSum_threeCumLen_add_take (x : ℕ × ℕ → ℕ) (j m k : ℕ)
    (hk : k ≤ (threeStageWord x m).length) :
    partialSum threeWeight (threeReduce x) j (threeCumLen x m + k) =
      partialSum threeWeight (threeReduce x) j (threeCumLen x m) +
        listWeight threeWeight j ((threeStageWord x m).take k) :=
  partialSum_add_eq_take threeWeight (threeReduce x) j (threeCumLen x m) (threeStageWord x m)
    (fun r hr => threeReduce_at_stage x m r hr) k hk

/-- Partial sum at every endpoint `threeCumLen x m`: equals `tripleWeight j (threeTriple x m)`. -/
theorem partialSum_threeCumLen (x : ℕ × ℕ → ℕ) (j : ℕ) :
    ∀ m : ℕ, partialSum threeWeight (threeReduce x) j (threeCumLen x m) =
      tripleWeight j (threeTriple x m)
  | 0 => by simp [threeCumLen, threeTriple, tripleWeight]
  | m + 1 => by
    rw [threeCumLen, partialSum_threeCumLen_add_take x j m (threeStageWord x m).length le_rfl,
        List.take_length, partialSum_threeCumLen x j m]
    unfold threeStageWord
    rw [listWeight_threeWeight, countThree_acbBlockWord_a,
        countThree_acbBlockWord_b, countThree_acbBlockWord_c]
    have hA : (threeTriple x m).1 ≤ (threeTriple x (m + 1)).1 := le_of_lt (threeTriple_fst_lt x m)
    have hB : (threeTriple x m).2.1 ≤ (threeTriple x (m + 1)).2.1 := threeTriple_snd_le x m
    have hC : (threeTriple x m).2.2 ≤ (threeTriple x (m + 1)).2.2 := threeTriple_thd_le x m
    dsimp only [tripleWeight]
    rw [Int.ofNat_sub hA, Int.ofNat_sub hB, Int.ofNat_sub hC, Int.mul_sub, Int.mul_sub]
    omega

/-- Continuity of `threeReduce : (ℕ × ℕ → ℕ) → (ℕ → ThreeLabel)`. -/
theorem threeReduce_continuous :
    letI : TopologicalSpace ThreeLabel := ⊥
    Continuous threeReduce := by
  let _ : TopologicalSpace ThreeLabel := ⊥
  have _ : DiscreteTopology ThreeLabel := ⟨rfl⟩
  rw [continuous_pi_iff]
  intro s
  apply continuous_of_depends_finset
  intro x
  refine ⟨Finset.range (s + 2) ×ˢ Finset.range (s + 2), fun x' hagree => ?_⟩
  have hxy : ∀ i ≤ s + 1, ∀ n ≤ s + 1, x' (i, n) = x (i, n) := by
    intro i hi n hn
    exact hagree (i, n) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩)
  have hm_le : threeStageOf x s ≤ s := threeStageOf_le_self x s
  have hst_eq : threeStageOf x' s = threeStageOf x s := by
    let m := threeStageOf x s
    have hc1 : threeCumLen x' m = threeCumLen x m :=
      threeCumLen_congr m fun i hi n hn => hxy i (by omega) n (by omega)
    have hsw : threeStageWord x' m = threeStageWord x m :=
      threeStageWord_congr fun i hi n hn => hxy i (by omega) n (by omega)
    have hc2 : threeCumLen x' (m + 1) = threeCumLen x (m + 1) := by
      simp only [threeCumLen, hc1, hsw]
    exact threeStageOf_eq_of_bounds x' (hc1.symm ▸ threeCumLen_threeStageOf_le x s)
      (hc2.symm ▸ threeStageOf_lt x s)
  have hc_eq : threeCumLen x' (threeStageOf x s) = threeCumLen x (threeStageOf x s) :=
    threeCumLen_congr (threeStageOf x s) fun i hi n hn => hxy i (by omega) n (by omega)
  have hsw_eq : threeStageWord x' (threeStageOf x s) = threeStageWord x (threeStageOf x s) :=
    threeStageWord_congr fun i hi n hn => hxy i (by omega) n (by omega)
  dsimp only [threeReduce]
  generalize_proofs hlt1 hlt2
  have hlem : ∀ {l₁ l₂ : List ThreeLabel} (hl : l₁ = l₂) {i₁ i₂ : ℕ} (hi : i₁ = i₂)
      (h1 : i₁ < l₁.length) (h2 : i₂ < l₂.length), l₁[i₁]'h1 = l₂[i₂]'h2 := by
    rintro _ _ rfl _ _ rfl _ _; rfl
  exact hlem (by rw [hst_eq, hsw_eq]) (by rw [hst_eq, hc_eq]) hlt1 hlt2

/-- Correctness: `threeReduce ⁻¹' {a | WExists threeWeight a} = MatrixSet`. -/
theorem threeReduce_preimage :
    threeReduce ⁻¹' {a : ℕ → ThreeLabel | WExists threeWeight a} = MatrixSet := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, WExists, MatrixSet]
  apply exists_congr
  intro j
  constructor
  · intro hinf B
    obtain ⟨T, hT⟩ := hinf B
    refine ⟨T, fun n hn => ?_⟩
    let m : ℕ := Nat.pair j n
    have hT_le : T ≤ threeCumLen x (m + 1) := by
      have h1 : n ≤ m := Nat.right_le_pair j n
      have h2 : m + 1 ≤ threeCumLen x (m + 1) := le_threeCumLen x (m + 1)
      omega
    have hbig := hT (threeCumLen x (m + 1)) hT_le
    rw [partialSum_threeCumLen x j (m + 1)] at hbig
    have hunp : Nat.unpair m = (j, n) := Nat.unpair_pair j n
    have heq := tripleWeight_succ_eq x j m (by rw [hunp])
    rw [hunp] at heq
    rw [heq] at hbig
    exact Int.ofNat_le.mp hbig
  · intro hmat B
    obtain ⟨N, hN⟩ := hmat B
    let M : ℕ := max B ((Finset.range N).sup (fun n => Nat.pair j n) + 2)
    have hM_pos : 1 ≤ M := by dsimp only [M]; omega
    have hend : ∀ m ≥ M, (B : ℤ) ≤ tripleWeight j (threeTriple x m) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans hM_pos hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      by_cases hcoord : (Nat.unpair m').1 = j
      · rw [tripleWeight_succ_eq x j m' hcoord]
        have hn_ge : N ≤ (Nat.unpair m').2 := by
          by_contra hlt
          push Not at hlt
          have hmem : (Nat.unpair m').2 ∈ Finset.range N := Finset.mem_range.mpr hlt
          have hsup : Nat.pair j (Nat.unpair m').2 ≤
              (Finset.range N).sup (fun n => Nat.pair j n) :=
            Finset.le_sup (f := fun n => Nat.pair j n) hmem
          have hpair : Nat.pair j (Nat.unpair m').2 = m' := by
            rw [← hcoord, Nat.pair_unpair]
          dsimp only [M] at hm
          omega
        exact_mod_cast hN (Nat.unpair m').2 hn_ge
      · have hne := tripleWeight_succ_ne_ge x j m' hcoord
        have hmB : B ≤ m' + 1 := le_trans (le_max_left _ _) hm
        have hmBZ : (B : ℤ) ≤ ((m' + 1 : ℕ) : ℤ) := by exact_mod_cast hmB
        exact le_trans hmBZ hne
    refine ⟨threeCumLen x M, fun s hs => ?_⟩
    let m := threeStageOf x s
    have hm_ge : M ≤ m := by
      by_contra hlt
      push Not at hlt
      have hle : m + 1 ≤ M := hlt
      have h1 := threeCumLen_mono x hle
      have h2 : s < threeCumLen x (m + 1) := threeStageOf_lt x s
      omega
    have hcum_le : threeCumLen x m ≤ s := threeCumLen_threeStageOf_le x s
    have hcum_lt : s < threeCumLen x (m + 1) := threeStageOf_lt x s
    let k := s - threeCumLen x m
    have hk_le : k ≤ (threeStageWord x m).length := by simp only [threeCumLen] at hcum_lt; omega
    have hs_eq : threeCumLen x m + k = s := by omega
    rw [← hs_eq, partialSum_threeCumLen_add_take x j m k hk_le, partialSum_threeCumLen x j m]
    let p := threeTriple x m
    let p' := threeTriple x (m + 1)
    have hA : p.1 ≤ p'.1 := le_of_lt (threeTriple_fst_lt x m)
    have hB : p.2.1 ≤ p'.2.1 := threeTriple_snd_le x m
    have hC : p.2.2 ≤ p'.2.2 := threeTriple_thd_le x m
    have hbound := acbBlockWord_take_weight_ge j p.1 p.2.1 p.2.2
      (p'.1 - p.1) (p'.2.1 - p.2.1) (p'.2.2 - p.2.2) k
    have hp'_eq :
        (p.1 + (p'.1 - p.1), p.2.1 + (p'.2.1 - p.2.1), p.2.2 + (p'.2.2 - p.2.2)) = p' := by
      ext <;> dsimp only <;> omega
    rw [hp'_eq] at hbound
    have hm1 : (B : ℤ) ≤ tripleWeight j p := hend m hm_ge
    have hm2 : (B : ℤ) ≤ tripleWeight j p' := hend (m + 1) (Nat.le_succ_of_le hm_ge)
    exact le_trans (le_min hm1 hm2) hbound

/-- Three-letter finite-alphabet strengthening: over `ThreeLabel = {a, b, c}` with
quadratic weights `w_j(a) = (j + 1)²`, `w_j(b) = -2(j + 1)`, `w_j(c) = 1`, the countable
disjunction `W_∃` is `Σ⁰₄`-complete under continuous reductions from Baire space and
uniformly positional for Eve on every set-sized arena. -/
theorem threeLetter_completeness_and_positionality :
    letI : TopologicalSpace ThreeLabel := ⊥
    Fintype.card ThreeLabel = 3 ∧
      IsSigma04Complete {a : ℕ → ThreeLabel | WExists threeWeight a} ∧
      ∀ (A : Arena.{u, w_u, 0} ThreeLabel), UniformlyPositionalOn A (WExists threeWeight) := by
  let _ : TopologicalSpace ThreeLabel := ⊥
  have _ : DiscreteTopology ThreeLabel := ⟨rfl⟩
  refine ⟨ThreeLabel.card_eq_three, ?_, fun A => FiniteList.positionality threeWeight A⟩
  refine ⟨WExists_isSigma04 threeWeight, fun D hD => ?_⟩
  obtain ⟨f, hf_cont, hf_pre⟩ := matrixSet_isSigma04Complete.2 D hD
  refine ⟨threeReduce ∘ f, threeReduce_continuous.comp hf_cont, ?_⟩
  rw [Set.preimage_comp, threeReduce_preimage, hf_pre]

end ThreeLetterReduction

/-! ### Minimality of three letters for `W_∃`: every binary-alphabet `W_∃` is `Π⁰₃` -/

section BinaryMinimality

theorem isPi01_empty {X : Type*} [TopologicalSpace X] : IsPi01 (∅ : Set X) :=
  isClosed_empty

theorem isPi01_univ {X : Type*} [TopologicalSpace X] : IsPi01 (Set.univ : Set X) :=
  isClosed_univ

theorem isSigma02_of_isPi01 {X : Type*} [TopologicalSpace X] {S : Set X} (h : IsPi01 S) :
    IsSigma02 S :=
  ⟨fun _ => S, fun _ => h, by ext x; simp⟩

theorem isPi03_of_isSigma02 {X : Type*} [TopologicalSpace X] {S : Set X} (h : IsSigma02 S) :
    IsPi03 S :=
  ⟨fun _ => S, fun _ => h, by ext x; simp⟩

theorem isPi03_empty {X : Type*} [TopologicalSpace X] : IsPi03 (∅ : Set X) :=
  isPi03_of_isSigma02 (isSigma02_of_isPi01 isPi01_empty)

theorem isPi03_univ {X : Type*} [TopologicalSpace X] : IsPi03 (Set.univ : Set X) :=
  isPi03_of_isSigma02 (isSigma02_of_isPi01 isPi01_univ)

theorem isSigma02_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsSigma02 A) (hB : IsSigma02 B) : IsSigma02 (A ∪ B) := by
  obtain ⟨f, hf, rfl⟩ := hA
  obtain ⟨g, hg, rfl⟩ := hB
  refine ⟨fun n => if n % 2 = 0 then f (n / 2) else g (n / 2), fun n => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hf (n / 2)
    · exact hg (n / 2)
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · refine ⟨2 * k, ?_⟩
        have h2 : (2 * k) / 2 = k := by omega
        simp [h2, hk]
      · refine ⟨2 * k + 1, ?_⟩
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp [h2, hk]
    · rintro ⟨n, hn⟩
      by_cases hpar : n % 2 = 0
      · simp only [hpar, ↓reduceIte] at hn
        exact Or.inl ⟨n / 2, hn⟩
      · simp only [hpar, ↓reduceIte] at hn
        exact Or.inr ⟨n / 2, hn⟩

theorem isPi03_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsPi03 A) (hB : IsPi03 B) : IsPi03 (A ∪ B) := by
  obtain ⟨f, hf, rfl⟩ := hA
  obtain ⟨g, hg, rfl⟩ := hB
  refine ⟨fun k => f (Nat.unpair k).1 ∪ g (Nat.unpair k).2,
    fun k => isSigma02_union (hf _) (hg _), ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_iInter]
  constructor
  · rintro (h1 | h2) k
    · exact Or.inl (h1 _)
    · exact Or.inr (h2 _)
  · intro hall
    by_cases h1 : ∀ m, x ∈ f m
    · exact Or.inl h1
    · push Not at h1
      obtain ⟨m, hm⟩ := h1
      refine Or.inr fun n => ?_
      have hk := hall (Nat.pair m n)
      rw [Nat.unpair_pair] at hk
      exact hk.resolve_left hm

theorem isPi03_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} (hφ : Continuous φ) {S : Set Y} (hS : IsPi03 S) :
    IsPi03 (φ ⁻¹' S) := by
  obtain ⟨f, hf, rfl⟩ := hS
  refine ⟨fun n => φ ⁻¹' f n, fun n => ?_, by ext x; simp⟩
  obtain ⟨g, hg, hfn⟩ := hf n
  refine ⟨fun m => φ ⁻¹' g m, fun m => (hg m).preimage hφ, ?_⟩
  dsimp only
  rw [hfn]; ext x; simp

theorem isPi01_partialSum_ge {C : Type v} [TopologicalSpace C] [DiscreteTopology C]
    (w : ℕ → C → ℤ) (i B N : ℕ) :
    IsPi01 {a : ℕ → C | ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n} := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hset : {a : ℕ → C | ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n} =
      ⋂ n : ℕ, ⋂ _ : N ≤ n, (fun a : ℕ → C => partialSum w a i n) ⁻¹'
        {z : ℤ | (B : ℤ) ≤ z} := by
    ext a; simp
  rw [IsPi01, hset]
  refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
  have hcont : Continuous (fun a : ℕ → C => partialSum w a i n) :=
    continuous_of_depends_finset fun a =>
      ⟨Finset.range n, fun b hb => partialSum_depends_range w i n a b hb⟩
  exact (isClosed_discrete {z : ℤ | (B : ℤ) ≤ z}).preimage hcont

theorem isPi03_singleCoord {C : Type v} [TopologicalSpace C] [DiscreteTopology C]
    (w : ℕ → C → ℤ) (i : ℕ) :
    IsPi03 {a : ℕ → C | TendsToPosInf (partialSum w a i)} := by
  refine ⟨fun B => {a : ℕ → C | ∃ N : ℕ, ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n},
    fun B => ⟨fun N => {a : ℕ → C | ∀ n ≥ N, (B : ℤ) ≤ partialSum w a i n},
      fun N => isPi01_partialSum_ge w i B N, by ext a; simp⟩, ?_⟩
  ext a
  simp [TendsToPosInf]

/-- Number of `true` entries among the first `n` letters of `a : ℕ → Bool`. -/
def countTrue (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countTrue a n + if a n then 1 else 0

theorem partialSum_bool_eq (w : ℕ → Bool → ℤ) (a : ℕ → Bool) (i : ℕ) :
    ∀ n : ℕ,
      partialSum w a i n =
        w i false * (n : ℤ) + (w i true - w i false) * (countTrue a n : ℤ)
  | 0 => by simp [partialSum, countTrue]
  | n + 1 => by
    rw [partialSum_succ, partialSum_bool_eq w a i n, countTrue]
    cases h : a n
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.natCast_add, Int.natCast_one,
        Int.mul_add, Int.mul_one]
      omega
    · simp only [↓reduceIte, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega

/-- Exact integer cross-slope identity for two binary-alphabet coordinates `i, j`:
`β_i · S_j(n) = β_j · S_i(n) + (α_j β_i - α_i β_j) · n`. -/
theorem bool_cross_slope (w : ℕ → Bool → ℤ) (a : ℕ → Bool) (i j n : ℕ) :
    (w i true - w i false) * partialSum w a j n =
      (w j true - w j false) * partialSum w a i n +
        (w j false * (w i true - w i false) - w i false * (w j true - w j false)) * (n : ℤ) := by
  rw [partialSum_bool_eq w a j n, partialSum_bool_eq w a i n]
  have halg : ∀ αi βi αj βj N K : ℤ,
      βi * (αj * N + βj * K) = βj * (αi * N + βi * K) + (αj * βi - αi * βj) * N := by
    intro αi βi αj βj N K
    rw [Int.mul_add, Int.mul_add, Int.sub_mul]
    have h1 : βi * (αj * N) = (αj * βi) * N := by
      rw [← Int.mul_assoc, Int.mul_comm βi αj]
    have h2 : βj * (αi * N) = (αi * βj) * N := by
      rw [← Int.mul_assoc, Int.mul_comm βj αi]
    have h3 : βi * (βj * K) = βj * (βi * K) := by
      rw [← Int.mul_assoc, Int.mul_comm βi βj, Int.mul_assoc]
    rw [h1, h2, h3]
    omega
  exact halg (w i false) (w i true - w i false) (w j false) (w j true - w j false)
    (n : ℤ) (countTrue a n : ℤ)

/-- Positive-slope subset `{a | ∃ i, 0 < β_i ∧ S_i^a(n) → +∞}` is `Π⁰₃` for `w : ℕ → Bool → ℤ`. -/
theorem bool_posSlope_isPi03 (w : ℕ → Bool → ℤ) :
    IsPi03 {a : ℕ → Bool |
      ∃ i : ℕ, 0 < w i true - w i false ∧ TendsToPosInf (partialSum w a i)} := by
  classical
  let α : ℕ → ℤ := fun i => w i false
  let β : ℕ → ℤ := fun i => w i true - w i false
  by_cases hmin :
      ∃ i₀ : ℕ, 0 < β i₀ ∧ ∀ i : ℕ, 0 < β i → α i * β i₀ ≤ α i₀ * β i
  · obtain ⟨i₀, hβ0, hdom⟩ := hmin
    have hset :
        {a : ℕ → Bool | ∃ i : ℕ, 0 < β i ∧ TendsToPosInf (partialSum w a i)} =
          {a : ℕ → Bool | TendsToPosInf (partialSum w a i₀)} := by
      ext a
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hβi, hi⟩ B
        obtain ⟨N, hN⟩ := hi (B * (β i).toNat)
        refine ⟨N, fun n hn => ?_⟩
        have hcross := bool_cross_slope w a i i₀ n
        have hdiff : 0 ≤ (α i₀ * β i - α i * β i₀) := by
          have := hdom i hβi; omega
        have hprod : 0 ≤ (α i₀ * β i - α i * β i₀) * (n : ℤ) :=
          Int.mul_nonneg hdiff (Int.natCast_nonneg n)
        have hSi : ((B * (β i).toNat : ℕ) : ℤ) ≤ partialSum w a i n := hN n hn
        have hβi_eq : ((β i).toNat : ℤ) = β i := Int.toNat_of_nonneg (le_of_lt hβi)
        have hSi' : (B : ℤ) * β i ≤ partialSum w a i n := by
          rw [Int.natCast_mul, hβi_eq] at hSi; exact hSi
        have h1 : (1 : ℤ) * ((B : ℤ) * β i) ≤ β i₀ * partialSum w a i n := by
          have hnn : (0 : ℤ) ≤ (B : ℤ) * β i := Int.mul_nonneg (Int.natCast_nonneg B) (le_of_lt hβi)
          have hb1 : (1 : ℤ) ≤ β i₀ := by omega
          exact le_trans (Int.mul_le_mul_of_nonneg_right hb1 hnn)
            (Int.mul_le_mul_of_nonneg_left hSi' (le_of_lt hβ0))
        have hmul : β i * (B : ℤ) ≤ β i * partialSum w a i₀ n := by
          have hcomm : β i * (B : ℤ) = (1 : ℤ) * ((B : ℤ) * β i) := by
            rw [Int.one_mul, Int.mul_comm]
          change β i * partialSum w a i₀ n =
            β i₀ * partialSum w a i n + (α i₀ * β i - α i * β i₀) * (n : ℤ) at hcross
          omega
        exact Int.le_of_mul_le_mul_left hmul hβi
      · intro h0; exact ⟨i₀, hβ0, h0⟩
    rw [hset]
    exact isPi03_singleCoord w i₀
  · have hnoMin : ∀ i : ℕ, 0 < β i → ∃ j : ℕ, 0 < β j ∧ α i * β j < α j * β i := by
      intro i hβi
      by_contra hnot
      push Not at hnot
      exact hmin ⟨i, hβi, hnot⟩
    apply isPi03_of_isSigma02
    let F : ℕ → Set (ℕ → Bool) := fun k =>
      let p := Nat.unpair k
      if 0 < β p.1 then {a : ℕ → Bool | ∀ n ≥ p.2, (0 : ℤ) ≤ partialSum w a p.1 n} else ∅
    refine ⟨F, fun k => ?_, ?_⟩
    · dsimp only [F]
      split_ifs
      · exact isPi01_partialSum_ge w (Nat.unpair k).1 0 (Nat.unpair k).2
      · exact isPi01_empty
    · ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hβi, hi⟩
        obtain ⟨N, hN⟩ := hi 0
        refine ⟨Nat.pair i N, ?_⟩
        dsimp only [F]
        rw [Nat.unpair_pair]
        have hβi' : 0 < β i := hβi
        simp only [hβi', ↓reduceIte]
        exact hN
      · rintro ⟨k, hk⟩
        dsimp only [F] at hk
        by_cases hβi : 0 < β (Nat.unpair k).1
        · simp only [hβi, ↓reduceIte] at hk
          let i := (Nat.unpair k).1
          let N := (Nat.unpair k).2
          obtain ⟨j, hβj, hstrict⟩ := hnoMin i hβi
          refine ⟨j, hβj, fun B => ?_⟩
          refine ⟨max N (B * (β i).toNat), fun n hn => ?_⟩
          have hcross := bool_cross_slope w a i j n
          have hSi : (0 : ℤ) ≤ partialSum w a i n := hk n (le_trans (le_max_left _ _) hn)
          have h1 : (0 : ℤ) ≤ β j * partialSum w a i n := Int.mul_nonneg (le_of_lt hβj) hSi
          have hgap : (1 : ℤ) ≤ α j * β i - α i * β j := by omega
          have h2 : (n : ℤ) ≤ (α j * β i - α i * β j) * (n : ℤ) := by
            have := Int.mul_le_mul_of_nonneg_right hgap (Int.natCast_nonneg n)
            rwa [Int.one_mul] at this
          have hnB : ((B * (β i).toNat : ℕ) : ℤ) ≤ (n : ℤ) :=
            Int.ofNat_le.mpr (le_trans (le_max_right _ _) hn)
          have hβi_eq : ((β i).toNat : ℤ) = β i := Int.toNat_of_nonneg (le_of_lt hβi)
          rw [Int.natCast_mul, hβi_eq, Int.mul_comm] at hnB
          have hmul : β i * (B : ℤ) ≤ β i * partialSum w a j n := by
            change β i * partialSum w a j n =
              β j * partialSum w a i n + (α j * β i - α i * β j) * (n : ℤ) at hcross
            omega
          exact Int.le_of_mul_le_mul_left hmul hβi
        · simp only [hβi, ↓reduceIte] at hk
          exact hk.elim

/-- For every countable weight family `w : ℕ → Bool → ℤ`, `W_∃` over `Bool` lies in `Π⁰₃`. -/
theorem bool_WExists_isPi03 (w : ℕ → Bool → ℤ) :
    IsPi03 {a : ℕ → Bool | WExists w a} := by
  let W0 : Set (ℕ → Bool) :=
    {a | ∃ i : ℕ, w i true - w i false = 0 ∧ TendsToPosInf (partialSum w a i)}
  let Wp : Set (ℕ → Bool) :=
    {a | ∃ i : ℕ, 0 < w i true - w i false ∧ TendsToPosInf (partialSum w a i)}
  let Wm : Set (ℕ → Bool) :=
    {a | ∃ i : ℕ, w i true - w i false < 0 ∧ TendsToPosInf (partialSum w a i)}
  have hdecomp : {a : ℕ → Bool | WExists w a} = W0 ∪ (Wp ∪ Wm) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_union, WExists, W0, Wp, Wm]
    constructor
    · rintro ⟨i, hi⟩
      rcases lt_trichotomy (w i true - w i false) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨i, hlt, hi⟩)
      · exact Or.inl ⟨i, heq, hi⟩
      · exact Or.inr (Or.inl ⟨i, hgt, hi⟩)
    · rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩ | ⟨i, _, hi⟩) <;> exact ⟨i, hi⟩
  have hW0 : IsPi03 W0 := by
    by_cases hpos : ∃ i : ℕ, w i true - w i false = 0 ∧ 0 < w i false
    · obtain ⟨i₀, hβ0, hα0⟩ := hpos
      have huniv : W0 = Set.univ := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, W0]
        refine ⟨i₀, hβ0, fun B => ⟨B, fun n hn => ?_⟩⟩
        rw [partialSum_bool_eq w a i₀ n, hβ0, Int.zero_mul, Int.add_zero]
        have h1 : (1 : ℤ) ≤ w i₀ false := by omega
        have h2 : (n : ℤ) ≤ w i₀ false * (n : ℤ) := by
          have := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg n)
          rwa [Int.one_mul] at this
        have hBn : (B : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
        omega
      rw [huniv]; exact isPi03_univ
    · have hempty : W0 = ∅ := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, W0]
        rintro ⟨i, hβ0, hi⟩
        have hαle : w i false ≤ 0 := by
          by_contra hlt; exact hpos ⟨i, hβ0, by omega⟩
        obtain ⟨N, hN⟩ := hi 1
        have h1 := hN N le_rfl
        rw [partialSum_bool_eq w a i N, hβ0, Int.zero_mul, Int.add_zero] at h1
        have hle0 : w i false * (N : ℤ) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hαle (Int.natCast_nonneg N)
        omega
      rw [hempty]; exact isPi03_empty
  have hWp : IsPi03 Wp := bool_posSlope_isPi03 w
  have hWm : IsPi03 Wm := by
    let wFlip : ℕ → Bool → ℤ := fun i b => w i (!b)
    let flipWord : (ℕ → Bool) → (ℕ → Bool) := fun a t => !(a t)
    have hcont : Continuous flipWord := by
      rw [continuous_pi_iff]
      intro t
      exact continuous_of_discreteTopology.comp (continuous_apply t)
    have hps : ∀ (a : ℕ → Bool) (i n : ℕ),
        partialSum wFlip (flipWord a) i n = partialSum w a i n := by
      intro a i n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [partialSum_succ, partialSum_succ, ih]
        simp [wFlip, flipWord]
    have hpre : Wm = flipWord ⁻¹'
        {b : ℕ → Bool |
          ∃ i : ℕ, 0 < wFlip i true - wFlip i false ∧ TendsToPosInf (partialSum wFlip b i)} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Wm]
      apply exists_congr
      intro i
      have hfun : partialSum wFlip (flipWord a) i = partialSum w a i := funext (hps a i)
      rw [hfun]
      dsimp only [wFlip]
      simp only [Bool.not_true, Bool.not_false]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    rw [hpre]
    exact isPi03_preimage hcont (bool_posSlope_isPi03 wFlip)
  rw [hdecomp]
  exact isPi03_union hW0 (isPi03_union hWp hWm)

/-- Minimality of three letters for `W_∃`: for every finite discrete alphabet `C` of
cardinality at most `2` and every countable weight family `w : ℕ → C → ℤ`, the objective
`W_∃ ⊆ C^ω` belongs to `Π⁰₃` (hence is never `Σ⁰₄`-complete). -/
theorem twoLetter_WExists_isPi03 {C : Type v} [TopologicalSpace C] [DiscreteTopology C]
    [Fintype C] (hcard : Fintype.card C ≤ 2) (w : ℕ → C → ℤ) :
    IsPi03 {a : ℕ → C | WExists w a} := by
  classical
  by_cases hemp : IsEmpty C
  · have hsub : {a : ℕ → C | WExists w a} = ∅ := by
      ext a; exact (hemp.false (a 0)).elim
    rw [hsub]; exact isPi03_empty
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨c₀⟩ := hemp
    have htwo : ∃ c₁ : C, ∀ c : C, c = c₀ ∨ c = c₁ := by
      by_cases hall : ∀ c : C, c = c₀
      · exact ⟨c₀, fun c => Or.inl (hall c)⟩
      · push Not at hall
        obtain ⟨c₁, hne⟩ := hall
        refine ⟨c₁, fun c => ?_⟩
        by_contra hneither
        push Not at hneither
        obtain ⟨hc0, hc1⟩ := hneither
        have hsub : ({c₀, c₁, c} : Finset C) ⊆ Finset.univ := Finset.subset_univ _
        have h3 : ({c₀, c₁, c} : Finset C).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hc1.symm]
          · simp [hne.symm, hc0.symm]
        have hle := Finset.card_le_card hsub
        rw [h3] at hle
        have : Fintype.card C = (Finset.univ : Finset C).card := rfl
        omega
    obtain ⟨c₁, hcov⟩ := htwo
    let ψ : C → Bool := fun c => if c = c₁ then true else false
    let wBool : ℕ → Bool → ℤ := fun i b => if b then w i c₁ else w i c₀
    have hw_eq : ∀ i c, wBool i (ψ c) = w i c := by
      intro i c
      dsimp only [ψ, wBool]
      by_cases hc : c = c₁
      · simp [hc]
      · simp only [hc, ↓reduceIte, Bool.false_eq_true]
        rcases hcov c with rfl | rfl
        · rfl
        · exact absurd rfl hc
    let φ : (ℕ → C) → (ℕ → Bool) := fun a t => ψ (a t)
    have hcont : Continuous φ := by
      rw [continuous_pi_iff]
      intro t
      have ht : Continuous (fun a : ℕ → C => a t) := continuous_apply t
      have hψ : Continuous ψ := continuous_of_discreteTopology
      exact hψ.comp ht
    have hps : ∀ (a : ℕ → C) (i n : ℕ), partialSum wBool (φ a) i n = partialSum w a i n := by
      intro a i n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [partialSum_succ, partialSum_succ, ih]
        dsimp only [φ]
        rw [hw_eq]
    have hpre : {a : ℕ → C | WExists w a} = φ ⁻¹' {b : ℕ → Bool | WExists wBool b} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, WExists]
      apply exists_congr
      intro i
      have hfun : partialSum wBool (φ a) i = partialSum w a i := funext (hps a i)
      rw [hfun]
    rw [hpre]
    exact isPi03_preimage hcont (bool_WExists_isPi03 wBool)

end BinaryMinimality

end PositionalUnions
