module

public import PositionalUnions.FiniteListMaps
public import PositionalUnions.FairDiagonal
public import PositionalUnions.Arenas
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Uniform Positionality by Finite Lists (Corollary 1.2 and Appendix A)

Tight slice maps determine one active list at each vertex. Its last entry is
the first old tag, or the floor at the current height. The resulting closure
rule instantiates the fair diagonal and minimum-history strategy compression:
* Lemma A.3 (`slicesClose`): slice gluing for finite-list certificates.
* Theorem A.4 (`graph_universality`): every graph satisfying `W_∃` maps into
  a well-ordered, target-down monotone, `W_∃`-sound certificate.
* Corollary 1.2 (`positionality`): uniform positionality of `W_∃` on every set-sized arena.
* Corollary A.5 (`finite_disjunction_positionality`): uniform positionality of finite
  disjunctions `WExistsFin`.
* Corollary A.6 (`cardinal_universal`): one certificate serving all graphs of vertex
  cardinality `< κ`.
-/

@[expose] public section

universe u z v

namespace PositionalUnions.FiniteList

open Filter
variable {C : Type v} {w : ℕ → C → ℤ} {k : ℕ}

/-- Lemma A.3 (Slice gluing): if every tight threshold slice `H_q` admits a finite-list
marked map, then so does `G`. -/
theorem slicesClose : SlicesClose (Mapping.family.{u, z, v} w) w := by
  classical
  intro k G i h pot sliceMaps
  let H := tightThresholdGraph w G i h
  let m (q : ℕ) : Mapping w (H q) := Classical.choice (sliceMaps q)
  let P (q : ℕ) := (m q).cert.tagged
  let tag (v : G.V) (q : ℕ) := if hv : q ≤ h v then (m q).tag ⟨v, hv⟩ else k
  let Stop (v : G.V) (q : ℕ) := q = h v ∨ (q ≤ h v ∧ tag v q < k)
  have ex (v : G.V) : ∃ q, Stop v q := ⟨h v, Or.inl rfl⟩
  let last (v : G.V) := Nat.find (ex v)
  have bound (v) : last v ≤ h v := Nat.find_min' (ex v) (Or.inl rfl)
  let entry (v : G.V) (q : ℕ) : (P q).padded.X :=
    if hq : q ≤ last v then (P q).real ((m q).taggedValue ⟨v, hq.trans (bound v)⟩)
    else (P q).stop
  let state (v : G.V) : Buffer.State P := ⟨h v, fun q => entry v q.val⟩
  have readSlot (v q) : Buffer.slot P (state v) q = entry v q := by
    by_cases hq : q < h v + 1
    · simp [Buffer.slot, state, hq]
    · have hx : ¬ q ≤ last v := fun hle => hq (by have := hle.trans (bound v); omega)
      simp [Buffer.slot, state, entry, hq, hx]
  refine ⟨{ cert := Buffer.certificate P i, val := state,
            tag := fun v => tag v (last v), edge := ?_ }⟩
  intro e
  let u := G.src e
  let v := G.tgt e
  let a := G.lbl e
  change Admits (Buffer.certificate P i) a (state u) (state v)
    (tag u (last u)) (tag v (last v)) (G.mark e)
  rcases lt_or_eq_of_le (pot e) with slack | tight
  · exact Or.inl (Or.inl slack)
  let weak := Buffer.W P a (state u) (state v)
  let strict := Buffer.S P a (state u) (state v)
  let b := min (last u) (last v)
  have common (q) (hq : q ≤ b) : strict q ∨ weak q ∧ ∃ j : Fin (k + 1),
      tag u q = j.val ∧ tag v q = j.val ∧
        ¬ (if hj : j.val < k then G.mark e ⟨j.val, hj⟩ else h v = q) := by
    have hu : q ≤ last u := hq.trans (min_le_left _ _)
    have hv : q ≤ last v := hq.trans (min_le_right _ _)
    have hu' := hu.trans (bound u)
    have hv' := hv.trans (bound v)
    let edge : (H q).E := ⟨e, hu', hv', tight.symm⟩
    rcases (m q).taggedEdge edge with hs | ⟨hw, j, h₁, h₂, hm⟩
    · left
      simp only [strict, Buffer.S, readSlot, entry, hu, hv, ↓reduceDIte]
      exact Certificate.real_strict.mpr hs
    · right
      constructor
      · simp only [weak, Buffer.W, readSlot, entry, hu, hv, ↓reduceDIte]
        exact Certificate.real_weak.mpr hw
      · exact ⟨j, by simp only [tag, hu', ↓reduceDIte]; exact h₁,
                by simp only [tag, hv', ↓reduceDIte]; exact h₂, hm⟩
  have wk (q) (hq : q ≤ b) : weak q := (common q hq).elim ((P q).padded.allow) And.left
  have progress (hs : ScanStrict weak strict) :
      (Buffer.certificate P i).strict a (state u) (state v) := Or.inr ⟨tight, hs⟩
  by_cases someStrict : ∃ q ≤ b, strict q
  · obtain ⟨q, hq, hs⟩ := someStrict
    exact Or.inl (progress ⟨q, fun j hj => wk j (hj.le.trans hq), hs⟩)
  by_cases grows : last u < last v
  · left
    apply progress
    refine ⟨last u + 1, fun j hj => wk j (le_min (by omega) (by omega)), ?_⟩
    have hv : last u + 1 ≤ last v := grows
    simp only [strict, Buffer.S, readSlot, entry, Nat.not_succ_le_self, hv, ↓reduceDIte]
    exact Certificate.stop_real _ _
  have vb : b = last v := min_eq_right (le_of_not_gt grows)
  obtain ⟨_, j, hju, hjv, absent⟩ := (common b le_rfl).resolve_left
    (fun hs => someStrict ⟨b, le_rfl, hs⟩)
  have old : j.val < k := by
    by_contra hj
    have floor : last v = h v := by
      rcases Nat.find_spec (ex v) with hf | ⟨_, hlt⟩
      · exact hf
      · exact (hj (hjv ▸ (vb ▸ hlt : tag v b < k))).elim
    apply absent
    simp only [hj, ↓reduceDIte]
    exact floor.symm.trans vb.symm
  have ub : last u = b :=
    le_antisymm (Nat.find_min' (ex u) (Or.inr ⟨(min_le_left _ _).trans (bound u), hju ▸ old⟩))
      (min_le_left _ _)
  have allWeak (q) : weak q := by
    by_cases hq : q ≤ b
    · exact wk q hq
    · have hu : ¬ q ≤ last u := ub ▸ hq
      have hv : ¬ q ≤ last v := vb ▸ hq
      simp only [weak, Buffer.W, readSlot, entry, hu, hv, ↓reduceDIte]
      exact Certificate.stop_stop _
  right
  refine ⟨Or.inr ⟨tight, Or.inr allWeak⟩, ⟨j.val, old⟩, ub ▸ hju, Or.inr ⟨vb ▸ hjv, ?_⟩⟩
  simpa only [old, ↓reduceDIte] using absent

/-- Theorem A.4 (Graph universality): every set-sized labelled graph satisfying `W_∃`
maps into a well-ordered, target-down monotone, `W_∃`-sound ordered certificate. -/
theorem graph_universality (G : LabeledGraph.{u, z, v} C) (hsat : G.SatisfiesWExists w) :
    ∃ (P : Certificate.{v, u + 1} w) (φ : G.V → P.X),
      ∀ e : G.E, P.strict (G.lbl e) (φ (G.src e)) (φ (G.tgt e)) := by
  obtain ⟨m⟩ := fair_diagonal (Mapping.family w) slicesClose G hsat
  refine ⟨m.cert, m.val, fun e => ?_⟩
  rcases m.edge e with hs | ⟨_, j, _⟩
  exacts [hs, j.elim0]

/-- Corollary 1.2 (Uniform positionality for integer scores): for every alphabet `C`,
countable weight family `w : ℕ → C → ℤ`, and set-sized arena `A`, `WExists w` is
uniformly positional for Eve. -/
theorem positionality (w : ℕ → C → ℤ) (A : Arena.{u, z, v} C) :
    UniformlyPositionalOn A (WExists w) := by
  apply min_history_strategy_compression A _ (WExists_prefix_independent w)
  intro G hG
  obtain ⟨P, φ, hφ⟩ := graph_universality G hG
  exact ⟨P.X, P.order, P.wf, fun x y a => P.strict a x y,
    fun _ _ _ _ step hle => P.strict_target_mono step hle,
    fun x a steps => P.strict_sound a x steps, φ, hφ⟩

/-- Corollary A.5 (Finite disjunctions): every finite disjunction of `d ≥ 1`
sum-to-infinity objectives is uniformly positional for Eve on every set-sized arena. -/
theorem finite_disjunction_positionality {d : ℕ} (hd : 0 < d)
    (w : Fin d → C → ℤ) (A : Arena.{u, z, v} C) :
    UniformlyPositionalOn A (WExistsFin w) := by
  let wExt : ℕ → C → ℤ := fun n c => w ⟨n % d, Nat.mod_lt n hd⟩ c
  have hps_eq : ∀ a (n : ℕ) (m : ℕ),
      partialSum wExt a n m = partialSumFin w a ⟨n % d, Nat.mod_lt n hd⟩ m := by
    intro a n m
    induction m with
    | zero => rfl
    | succ m ih => simp [partialSum_succ, partialSumFin, ih, wExt]
  have hW_eq : WExists wExt = WExistsFin w := by
    funext a
    apply propext
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨⟨n % d, Nat.mod_lt n hd⟩, ?_⟩
      have hfun : partialSum wExt a n = partialSumFin w a ⟨n % d, Nat.mod_lt n hd⟩ :=
        funext (hps_eq a n)
      rwa [← hfun]
    · rintro ⟨i, hi⟩
      refine ⟨i.val, ?_⟩
      have hmod : (⟨i.val % d, Nat.mod_lt i.val hd⟩ : Fin d) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hfun : partialSum wExt a i.val = partialSumFin w a i := by
        funext m
        rw [hps_eq a i.val m, hmod]
      rwa [hfun]
  rw [← hW_eq]
  exact positionality wExt A

/-- Build a simple labelled graph from a vertex subset `S : A → Prop` and edge predicate
`R : A → C → A → Prop`. -/
def presentationGraph {C : Type u} {A : Type u}
    (S : A → Prop) (R : A → C → A → Prop) : LabeledGraph.{u, u, u} C where
  V := {x : A // S x}
  E := {t : A × C × A // S t.1 ∧ S t.2.2 ∧ R t.1 t.2.1 t.2.2}
  src e := ⟨e.val.1, e.property.1⟩
  tgt e := ⟨e.val.2.2, e.property.2.1⟩
  lbl e := e.val.2.1

/-- Index type of `W_∃`-satisfying presentations on `κ.out`, wrapped as a fresh structure
so it can be equipped cleanly with a well-order. -/
private structure CardinalPres {C : Type u} (w : ℕ → C → ℤ) (κ : Cardinal.{u}) : Type u where
  S : κ.out → Prop
  R : κ.out → C → κ.out → Prop
  sat : (presentationGraph S R).SatisfiesWExists w

private noncomputable instance {C : Type u} {w : ℕ → C → ℤ} {κ : Cardinal.{u}} :
    LinearOrder (CardinalPres w κ) :=
  open Classical in linearOrderOfSTO WellOrderingRel

private instance {C : Type u} {w : ℕ → C → ℤ} {κ : Cardinal.{u}} :
    WellFoundedLT (CardinalPres w κ) :=
  IsWellOrder.wf (r := WellOrderingRel)

/-- Corollary A.6 (Cardinal-universal targets): for every alphabet `C : Type u`,
countable weight family `w : ℕ → C → ℤ`, and cardinal `κ : Cardinal.{u}`, there exists a
single well-ordered, target-down monotone, `W_∃`-sound certificate `P` into which every
labelled graph `G` with `#G.V < κ` satisfying `W_∃` admits a homomorphism. -/
theorem cardinal_universal {C : Type u} (w : ℕ → C → ℤ) (κ : Cardinal.{u}) :
    ∃ (P : Certificate.{u, u + 1} w),
      ∀ (G : LabeledGraph.{u, z, u} C),
        Cardinal.mk G.V < κ → G.SatisfiesWExists w →
        ∃ φ : G.V → P.X, ∀ e : G.E, P.strict (G.lbl e) (φ (G.src e)) (φ (G.tgt e)) := by
  classical
  let A : Type u := κ.out
  have hmap_pres : ∀ p : CardinalPres w κ,
      Nonempty (Mapping.{u, u, u} w (presentationGraph p.S p.R).withZeroMarks) :=
    fun p => fair_diagonal (Mapping.family.{u, u, u} w) slicesClose
      (presentationGraph p.S p.R) p.sat
  let m : ∀ p : CardinalPres w κ,
      Mapping.{u, u, u} w (presentationGraph p.S p.R).withZeroMarks :=
    fun p => Classical.choice (hmap_pres p)
  let P : Certificate.{u, u + 1} w := Certificate.orderedSum (fun p => (m p).cert)
  refine ⟨P, fun G hcard hsat => ?_⟩
  have hle : Cardinal.mk G.V ≤ Cardinal.mk A := by
    rw [Cardinal.mk_out κ]
    exact le_of_lt hcard
  obtain ⟨f⟩ := (Cardinal.le_def G.V A).mp hle
  let S : A → Prop := fun x => ∃ v : G.V, f v = x
  let R : A → C → A → Prop := fun x a y =>
    ∃ e : G.E, f (G.src e) = x ∧ G.lbl e = a ∧ f (G.tgt e) = y
  have hsat_p : (presentationGraph S R).SatisfiesWExists w := by
    intro π
    let eG : ℕ → G.E := fun n => Classical.choose (π.e n).property.2.2
    have heG_spec : ∀ n,
        f (G.src (eG n)) = (π.e n).val.1 ∧
        G.lbl (eG n) = (π.e n).val.2.1 ∧
        f (G.tgt (eG n)) = (π.e n).val.2.2 :=
      fun n => Classical.choose_spec (π.e n).property.2.2
    let vG : ℕ → G.V := fun n => G.src (eG n)
    have htgt_G : ∀ n, G.tgt (eG n) = vG (n + 1) := by
      intro n
      apply f.injective
      have h1 := (heG_spec n).2.2
      have h2 := (heG_spec (n + 1)).1
      have h3 : (π.e n).val.2.2 = (π.v (n + 1)).val := congrArg Subtype.val (π.htgt n)
      have h4 : (π.e (n + 1)).val.1 = (π.v (n + 1)).val := congrArg Subtype.val (π.hsrc (n + 1))
      exact h1.trans (h3.trans (h4.symm.trans h2.symm))
    let πG : G.InfinitePath :=
      { v := vG, e := eG, hsrc := fun _ => rfl, htgt := htgt_G }
    have hlbl_eq : (fun n => G.lbl (πG.e n)) = (fun n => (presentationGraph S R).lbl (π.e n)) := by
      funext n
      exact (heG_spec n).2.1
    rw [← hlbl_eq]
    exact hsat πG
  let p : CardinalPres w κ := ⟨S, R, hsat_p⟩
  refine ⟨fun v => ⟨p, (m p).val ⟨f v, v, rfl⟩⟩, fun e => ?_⟩
  let ep : (presentationGraph S R).E :=
    ⟨(f (G.src e), G.lbl e, f (G.tgt e)), ⟨G.src e, rfl⟩, ⟨G.tgt e, rfl⟩, ⟨e, rfl, rfl, rfl⟩⟩
  have hstep : (m p).cert.strict (G.lbl e) ((m p).val ⟨f (G.src e), G.src e, rfl⟩)
      ((m p).val ⟨f (G.tgt e), G.tgt e, rfl⟩) := by
    rcases (m p).edge ep with hs | ⟨_, j, _⟩
    exacts [hs, j.elim0]
  exact (Certificate.sum_same (fun q : CardinalPres w κ => (m q).cert)).mpr hstep

end PositionalUnions.FiniteList
