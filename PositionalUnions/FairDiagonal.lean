module

public import PositionalUnions.Graphs
public import Mathlib.Data.Nat.Find

/-!
# Intrinsic Energy and Fair Diagonalization

This module formalizes the graph-level fair diagonalization engine used in Appendix A:
* `Subgraph G`: ambient subgraphs of a fixed `LabeledGraph G` supporting cones,
  tight threshold subgraphs, and persistent bad cores without nested subtype towers.
* `HasFiniteEnergy`, `intrinsicEnergyNat`, the nonnegative `w_j`-potential inequality
  in the finite-energy case, and arbitrarily negative paths in the infinite-energy case.
* `SlicesClose` and `fair_diagonal`: any family `F : MarkedMaps C` closed under tight
  threshold slices maps every graph satisfying `W_∃`.
-/

@[expose] public section

universe u w_u v

namespace PositionalUnions

/-! ### Path indexing and partial-sum correspondence -/

section PathIndexing

/-- `n`-th edge of a finite path `p` (for `n < p.length`). -/
def LabeledGraph.Path.nthEdge {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y) (n : ℕ), n < p.length → G.E
  | _, _, .nil _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _, .cons e _ _, 0, _ => e
  | _, _, .cons _ _ p, n + 1, hn => p.nthEdge n (Nat.lt_of_succ_lt_succ hn)

/-- `n`-th vertex of a finite path `p` (for `n ≤ p.length`). -/
def LabeledGraph.Path.nthVertex {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y) (n : ℕ), n ≤ p.length → G.V
  | x, _, .nil _, _, _ => x
  | x, _, .cons _ _ _, 0, _ => x
  | _, _, .cons _ _ p, n + 1, hn => p.nthVertex n (Nat.le_of_succ_le_succ hn)

theorem LabeledGraph.Path.nthEdge_congr_idx {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} (p : G.Path x y) {m n : ℕ} (h : m = n) (hm : m < p.length) (hn : n < p.length) :
    p.nthEdge m hm = p.nthEdge n hn := by
  subst h; rfl

theorem LabeledGraph.Path.nthEdge_congr_path {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} {p q : G.Path x y} (hp : p = q) {n : ℕ} (hp' : n < p.length) (hq' : n < q.length) :
    p.nthEdge n hp' = q.nthEdge n hq' := by
  subst hp; rfl

theorem LabeledGraph.Path.nthVertex_congr_path {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} {p q : G.Path x y} (hp : p = q) {n : ℕ} (hp' : n ≤ p.length) (hq' : n ≤ q.length) :
    p.nthVertex n hp' = q.nthVertex n hq' := by
  subst hp; rfl

theorem LabeledGraph.Path.nthVertex_length {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y), p.nthVertex p.length le_rfl = y
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ p => p.nthVertex_length

theorem LabeledGraph.Path.src_nthEdge {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y) (n : ℕ) (hn : n < p.length),
      G.src (p.nthEdge n hn) = p.nthVertex n (le_of_lt hn)
  | _, _, .nil _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _, .cons _ hs _, 0, _ => hs
  | _, _, .cons _ _ p, n + 1, hn => p.src_nthEdge n (Nat.lt_of_succ_lt_succ hn)

theorem LabeledGraph.Path.tgt_nthEdge {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y) (n : ℕ) (hn : n < p.length),
      G.tgt (p.nthEdge n hn) = p.nthVertex (n + 1) hn
  | _, _, .nil _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _, .cons _ _ (.nil _), 0, _ => rfl
  | _, _, .cons _ _ (.cons _ _ _), 0, _ => rfl
  | _, _, .cons _ _ p, n + 1, hn => p.tgt_nthEdge n (Nat.lt_of_succ_lt_succ hn)

theorem LabeledGraph.Path.nthEdge_append_left {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y z : G.V} (p : G.Path x y) (q : G.Path y z) (n : ℕ) (hn : n < p.length),
      (p.append q).nthEdge n (by simp; omega) = p.nthEdge n hn
  | _, _, _, .nil _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _, _, .cons _ _ _, _, 0, _ => rfl
  | _, _, _, .cons _ _ p, q, n + 1, hn =>
    p.nthEdge_append_left q n (Nat.lt_of_succ_lt_succ hn)

theorem LabeledGraph.Path.nthVertex_append_left {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y z : G.V} (p : G.Path x y) (q : G.Path y z) (n : ℕ) (hn : n ≤ p.length),
      (p.append q).nthVertex n (by simp; omega) = p.nthVertex n hn
  | _, _, _, .nil _, q, 0, _ => by cases q <;> rfl
  | _, _, _, .nil _, _, _ + 1, hn => absurd hn (Nat.not_succ_le_zero _)
  | _, _, _, .cons _ _ _, _, 0, _ => rfl
  | _, _, _, .cons _ _ p, q, n + 1, hn =>
    p.nthVertex_append_left q n (Nat.le_of_succ_le_succ hn)

theorem LabeledGraph.Path.nthEdge_append_right {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y z : G.V} (p : G.Path x y) (q : G.Path y z) (n : ℕ) (hn : n < q.length),
      (p.append q).nthEdge (p.length + n) (by simp; omega) = q.nthEdge n hn
  | _, _, _, .nil _, q, n, hn => by simp [LabeledGraph.Path.append]
  | _, _, _, .cons e hs p, q, n, hn => by
    have hidx : (LabeledGraph.Path.cons e hs p).length + n = (p.length + n) + 1 := by
      simp; omega
    have h1 := LabeledGraph.Path.nthEdge_congr_idx
      ((LabeledGraph.Path.cons e hs p).append q) hidx (by simp; omega) (by simp; omega)
    exact h1.trans (p.nthEdge_append_right q n hn)

theorem LabeledGraph.Path.nthEdge_mem_edges {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y) (n : ℕ) (hn : n < p.length),
      p.nthEdge n hn ∈ p.edges
  | _, _, .nil _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _, .cons _ _ _, 0, _ => List.mem_cons_self
  | _, _, .cons _ _ p, n + 1, hn =>
    List.mem_cons_of_mem _ (p.nthEdge_mem_edges n (Nat.lt_of_succ_lt_succ hn))

theorem LabeledGraph.Path.exists_nthEdge_of_mem {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y) {e : G.E}, e ∈ p.edges →
      ∃ (n : ℕ) (hn : n < p.length), p.nthEdge n hn = e
  | _, _, .nil _, _, hmem => absurd hmem List.not_mem_nil
  | _, _, .cons e₀ _ p, e, hmem => by
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨n, hn, heq⟩ := p.exists_nthEdge_of_mem htail
      exact ⟨n + 1, Nat.succ_lt_succ hn, heq⟩

theorem partialSum_eq_path_weight {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (w : ℕ → C → ℤ) (i : ℕ) :
    ∀ {x y : G.V} (p : G.Path x y) (a : ℕ → C),
      (∀ (n : ℕ) (hn : n < p.length), a n = G.lbl (p.nthEdge n hn)) →
      partialSum w a i p.length = p.weight w i
  | _, _, .nil _, _, _ => rfl
  | _, _, .cons e hs p, a, ha => by
    have hshift : ∀ n (hn : n < p.length), a (n + 1) = G.lbl (p.nthEdge n hn) :=
      fun n hn => ha (n + 1) (Nat.succ_lt_succ hn)
    have hih := partialSum_eq_path_weight w i p (fun n => a (n + 1)) hshift
    have hshift_sum : ∀ m, partialSum w a i (m + 1) =
        w i (a 0) + partialSum w (fun n => a (n + 1)) i m := by
      intro m
      induction m with
      | zero => simp [partialSum]
      | succ m ihm =>
        rw [partialSum_succ w a i (m + 1), partialSum_succ w (fun n => a (n + 1)) i m, ihm]
        omega
    rw [LabeledGraph.Path.length_cons, hshift_sum, hih, ha 0 (Nat.succ_pos _)]
    rfl

end PathIndexing

/-! ### Ambient subgraphs of a fixed `LabeledGraph G` -/

/-- An ambient subgraph `K` of a fixed labelled multigraph `G`. -/
structure Subgraph {C : Type v} (G : LabeledGraph.{u, w_u, v} C) where
  VSub : G.V → Prop
  ESub : G.E → Prop
  src_mem : ∀ e, ESub e → VSub (G.src e)
  tgt_mem : ∀ e, ESub e → VSub (G.tgt e)

namespace Subgraph

/-- The full graph `G` as a subgraph of itself. -/
def top {C : Type v} (G : LabeledGraph.{u, w_u, v} C) : Subgraph G where
  VSub _ := True
  ESub _ := True
  src_mem _ _ := trivial
  tgt_mem _ _ := trivial

/-- Inclusion of subgraphs of `G`. -/
def Sub {C : Type v} {G : LabeledGraph.{u, w_u, v} C} (K₁ K₂ : Subgraph G) : Prop :=
  (∀ v, K₁.VSub v → K₂.VSub v) ∧ (∀ e, K₁.ESub e → K₂.ESub e)

theorem Sub.refl {C : Type v} {G : LabeledGraph.{u, w_u, v} C} (K : Subgraph G) : K.Sub K :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem Sub.trans {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {K₁ K₂ K₃ : Subgraph G}
    (h₁ : K₁.Sub K₂) (h₂ : K₂.Sub K₃) : K₁.Sub K₃ :=
  ⟨fun v hv => h₂.1 v (h₁.1 v hv), fun e he => h₂.2 e (h₁.2 e he)⟩

/-- Convert a subgraph `K` to a standalone `LabeledGraph`. -/
@[reducible] def toLabeledGraph {C : Type v} {G : LabeledGraph.{u, w_u, v} C} (K : Subgraph G) :
    LabeledGraph.{u, w_u, v} C where
  V := {v : G.V // K.VSub v}
  E := {e : G.E // K.ESub e}
  src e := ⟨G.src e.val, K.src_mem e.val e.property⟩
  tgt e := ⟨G.tgt e.val, K.tgt_mem e.val e.property⟩
  lbl e := G.lbl e.val

/-- Convert a subgraph `K` with an ambient edge marking to a `MarkedGraph`. -/
@[reducible] def toMarkedGraph {C : Type v} {G : LabeledGraph.{u, w_u, v} C} (K : Subgraph G)
    {k : ℕ} (mark : G.E → Fin k → Prop) : MarkedGraph.{u, w_u, v} C k where
  toLabeledGraph := K.toLabeledGraph
  mark e := mark e.val

/-- Lift a path in `K.toLabeledGraph` to a path in the ambient graph `G`. -/
def liftPath {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {K : Subgraph G} :
    ∀ {x y : K.toLabeledGraph.V}, K.toLabeledGraph.Path x y → G.Path x.val y.val
  | _, _, .nil x => .nil x.val
  | _, _, .cons e hs p => .cons e.val (congrArg Subtype.val hs) (liftPath p)

@[simp] theorem liftPath_length {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {K : Subgraph G} :
    ∀ {x y : K.toLabeledGraph.V} (p : K.toLabeledGraph.Path x y),
      (liftPath p).length = p.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ p => congrArg (· + 1) (liftPath_length p)

theorem liftPath_weight {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {K : Subgraph G}
    (w : ℕ → C → ℤ) (i : ℕ) :
    ∀ {x y : K.toLabeledGraph.V} (p : K.toLabeledGraph.Path x y),
      (liftPath p).weight w i = p.weight w i
  | _, _, .nil _ => rfl
  | _, _, .cons e _ p => congrArg (w i (G.lbl e.val) + ·) (liftPath_weight w i p)

theorem liftPath_edges {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {K : Subgraph G} :
    ∀ {x y : K.toLabeledGraph.V} (p : K.toLabeledGraph.Path x y),
      (liftPath p).edges = p.edges.map Subtype.val
  | _, _, .nil _ => rfl
  | _, _, .cons e _ p => congrArg (e.val :: ·) (liftPath_edges p)

theorem liftPath_mem_ESub {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {K : Subgraph G}
    {x y : K.toLabeledGraph.V} (p : K.toLabeledGraph.Path x y) {e : G.E}
    (he : e ∈ (liftPath p).edges) : K.ESub e := by
  rw [liftPath_edges] at he
  obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
  exact e'.property

/-- Restrict `K` to the induced subgraph on `{v | P v}`. -/
def restrictV {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (P : G.V → Prop) : Subgraph G where
  VSub v := K.VSub v ∧ P v
  ESub e := K.ESub e ∧ P (G.src e) ∧ P (G.tgt e)
  src_mem e he := ⟨K.src_mem e he.1, he.2.1⟩
  tgt_mem e he := ⟨K.tgt_mem e he.1, he.2.2⟩

theorem restrictV_sub {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (P : G.V → Prop) : (K.restrictV P).Sub K :=
  ⟨fun _ h => h.1, fun _ h => h.1⟩

/-- Reachable cone of `v` inside `K` as an ambient subgraph of `G`. -/
def cone {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (v : G.V) (hv : K.VSub v) : Subgraph G :=
  K.restrictV (fun u => ∃ hu : K.VSub u, K.toLabeledGraph.Reachable ⟨v, hv⟩ ⟨u, hu⟩)

theorem cone_sub {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (v : G.V) (hv : K.VSub v) : (K.cone v hv).Sub K :=
  K.restrictV_sub _

theorem cone_self {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (v : G.V) (hv : K.VSub v) : (K.cone v hv).VSub v :=
  ⟨hv, hv, LabeledGraph.Reachable.refl _ _⟩

theorem cone_all_reachable {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (v : G.V) (hv : K.VSub v)
    (u : G.V) (hu : (K.cone v hv).VSub u) :
    (K.cone v hv).toLabeledGraph.Reachable ⟨v, K.cone_self v hv⟩ ⟨u, hu⟩ := by
  obtain ⟨_, huK, ⟨p⟩⟩ := hu
  have hcl : ∀ e : K.toLabeledGraph.E,
      K.toLabeledGraph.Reachable ⟨v, hv⟩ (K.toLabeledGraph.src e) →
      K.toLabeledGraph.Reachable ⟨v, hv⟩ (K.toLabeledGraph.tgt e) :=
    fun e hs => hs.trans (LabeledGraph.Reachable.of_edge e)
  let p_ind := (p.toInducedOfClosed hcl (LabeledGraph.Reachable.refl _ _)).2
  have hmap : ∀ {x y : (K.toLabeledGraph.inducedSubgraph
      (K.toLabeledGraph.Reachable ⟨v, hv⟩)).V},
      (K.toLabeledGraph.inducedSubgraph (K.toLabeledGraph.Reachable ⟨v, hv⟩)).Path x y →
      (K.cone v hv).toLabeledGraph.Path
        ⟨x.val.val, ⟨x.val.property, x.val.property, x.property⟩⟩
        ⟨y.val.val, ⟨y.val.property, y.val.property, y.property⟩⟩ := by
    intro x y q
    induction q with
    | nil a => exact .nil _
    | cons e hs q ih =>
      exact .cons ⟨e.val.val, ⟨e.val.property,
          ⟨K.src_mem e.val.val e.val.property, e.property.1⟩,
          ⟨K.tgt_mem e.val.val e.val.property, e.property.2⟩⟩⟩
        (Subtype.ext (congrArg (fun z => z.val.val) hs)) ih
  exact ⟨hmap p_ind⟩

/-- If every cone of `K` is unmappable, then every cone of `K.cone v hv` is unmappable. -/
theorem cone_preserves_badness {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (F : MarkedMaps.{u, w_u, v} C) {k : ℕ} (K : Subgraph G) (mark : G.E → Fin k → Prop)
    (hbad : ∀ u (hu : K.VSub u), ¬ F.Maps ((K.toMarkedGraph mark).cone ⟨u, hu⟩))
    (v : G.V) (hv : K.VSub v)
    (u : G.V) (hu : (K.cone v hv).VSub u) :
    ¬ F.Maps (((K.cone v hv).toMarkedGraph mark).cone ⟨u, hu⟩) := by
  intro hm
  have hmap : ∀ {a b : ((K.toMarkedGraph mark).cone ⟨v, hv⟩).V},
      ((K.toMarkedGraph mark).cone ⟨v, hv⟩).toLabeledGraph.Path a b →
      (K.cone v hv).toLabeledGraph.Path
        ⟨a.val.val, ⟨a.val.property, a.val.property, a.property⟩⟩
        ⟨b.val.val, ⟨b.val.property, b.val.property, b.property⟩⟩ := by
    intro a b q
    induction q with
    | nil c => exact .nil _
    | cons e' hs' q' ih =>
      exact .cons ⟨e'.val.val, ⟨e'.val.property,
        ⟨K.src_mem e'.val.val e'.val.property, e'.property.1⟩,
        ⟨K.tgt_mem e'.val.val e'.val.property, e'.property.2⟩⟩⟩
        (Subtype.ext (congrArg (fun z => z.val.val) hs')) ih
  have h1 : F.Maps (((K.toMarkedGraph mark).cone ⟨v, hv⟩).cone ⟨⟨u, hu.1⟩, hu.2.2⟩) := by
    refine F.ofHom
      (G₁ := ((K.toMarkedGraph mark).cone ⟨v, hv⟩).cone ⟨⟨u, hu.1⟩, hu.2.2⟩)
      (G₂ := ((K.cone v hv).toMarkedGraph mark).cone ⟨u, hu⟩)
      (fun x => ⟨⟨x.val.val.val, ⟨x.val.val.property, x.val.val.property, x.val.property⟩⟩,
        let ⟨p⟩ := x.property; ⟨hmap p⟩⟩)
      (fun e => ⟨⟨e.val.val.val, ⟨e.val.val.property,
          ⟨K.src_mem e.val.val.val e.val.val.property, e.val.property.1⟩,
          ⟨K.tgt_mem e.val.val.val e.val.val.property, e.val.property.2⟩⟩⟩,
        let ⟨p⟩ := e.property.1; ⟨hmap p⟩,
        let ⟨p⟩ := e.property.2; ⟨hmap p⟩⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm
  exact hbad u hu.1
    ((F.cone_cone_iff (G := K.toMarkedGraph mark) ⟨v, hv⟩ ⟨⟨u, hu.1⟩, hu.2.2⟩).mp h1)

/-- Tight threshold subgraph `H_q` of `K` as an ambient subgraph of `G`. -/
def tightThreshold {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (w : ℕ → C → ℤ) (i : ℕ) (h : G.V → ℕ) (q : ℕ) : Subgraph G where
  VSub v := K.VSub v ∧ q ≤ h v
  ESub e := K.ESub e ∧ q ≤ h (G.src e) ∧ q ≤ h (G.tgt e) ∧
    (h (G.src e) : ℤ) + w i (G.lbl e) = (h (G.tgt e) : ℤ)
  src_mem e he := ⟨K.src_mem e he.1, he.2.1⟩
  tgt_mem e he := ⟨K.tgt_mem e he.1, he.2.2.1⟩

theorem tightThreshold_sub {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (w : ℕ → C → ℤ) (i : ℕ) (h : G.V → ℕ) (q : ℕ) :
    (K.tightThreshold w i h q).Sub K :=
  ⟨fun _ hv => hv.1, fun _ he => he.1⟩

/-- Extend a `k`-marking to a `(k + 1)`-marking with marker `k` firing at `h (tgt e) = q`. -/
def extendMark {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {k : ℕ}
    (mark : G.E → Fin k → Prop) (h : G.V → ℕ) (q : ℕ) (e : G.E) (r : Fin (k + 1)) : Prop :=
  if hr : r.val < k then mark e ⟨r.val, hr⟩ else h (G.tgt e) = q

theorem maps_tightThreshold_iff {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (F : MarkedMaps.{u, w_u, v} C) (w : ℕ → C → ℤ) {k : ℕ} (K : Subgraph G)
    (mark : G.E → Fin k → Prop)
    (i : ℕ) (h : G.V → ℕ) (q : ℕ) :
    F.Maps ((K.tightThreshold w i h q).toMarkedGraph (extendMark mark h q)) ↔
      F.Maps (tightThresholdGraph w (K.toMarkedGraph mark) i (fun v => h v.val) q) := by
  constructor
  · intro hm
    exact F.ofHom
      (G₁ := tightThresholdGraph w (K.toMarkedGraph mark) i (fun v => h v.val) q)
      (G₂ := (K.tightThreshold w i h q).toMarkedGraph (extendMark mark h q))
      (fun x => ⟨x.val.val, x.val.property, x.property⟩)
      (fun e => ⟨e.val.val, e.val.property, e.property.1, e.property.2.1, e.property.2.2⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm
  · intro hm
    exact F.ofHom
      (G₁ := (K.tightThreshold w i h q).toMarkedGraph (extendMark mark h q))
      (G₂ := tightThresholdGraph w (K.toMarkedGraph mark) i (fun v => h v.val) q)
      (fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩)
      (fun e => ⟨⟨e.val, e.property.1⟩, e.property.2.1, e.property.2.2.1, e.property.2.2.2⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm

/-- Persistent bad core of `K` as an ambient subgraph of `G`. -/
def coreOf {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (F : MarkedMaps.{u, w_u, v} C) {k : ℕ} (mark : G.E → Fin k → Prop) :
    Subgraph G :=
  K.restrictV (fun v => ∃ hv : K.VSub v, ¬ F.Good (K.toMarkedGraph mark) ⟨v, hv⟩)

theorem core_sub {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (K : Subgraph G) (F : MarkedMaps.{u, w_u, v} C) {k : ℕ} (mark : G.E → Fin k → Prop) :
    (K.coreOf F mark).Sub K :=
  K.restrictV_sub _

theorem core_nonempty {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (F : MarkedMaps.{u, w_u, v} C) {k : ℕ} (K : Subgraph G) (mark : G.E → Fin k → Prop)
    (hbad : ¬ F.Maps (K.toMarkedGraph mark)) :
    ∃ v : G.V, (K.coreOf F mark).VSub v := by
  obtain ⟨⟨v, hv⟩⟩ := F.core_nonempty hbad
  exact ⟨v.val, v.property, v.property, hv⟩

theorem core_cone_bad {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (F : MarkedMaps.{u, w_u, v} C) {k : ℕ} (K : Subgraph G) (mark : G.E → Fin k → Prop)
    (v : G.V) (hv : (K.coreOf F mark).VSub v) :
    ¬ F.Maps (((K.coreOf F mark).toMarkedGraph mark).cone ⟨v, hv⟩) := by
  intro hm
  have hmap : ∀ {a b : (F.BadCore (K.toMarkedGraph mark)).V},
      (F.BadCore (K.toMarkedGraph mark)).toLabeledGraph.Path a b →
      (K.coreOf F mark).toLabeledGraph.Path
        ⟨a.val.val, ⟨a.val.property, a.val.property, a.property⟩⟩
        ⟨b.val.val, ⟨b.val.property, b.val.property, b.property⟩⟩ := by
    intro a b q
    induction q with
    | nil c => exact .nil _
    | cons e' hs' q' ih =>
      exact .cons ⟨e'.val.val, ⟨e'.val.property,
        ⟨K.src_mem e'.val.val e'.val.property, e'.property.1⟩,
        ⟨K.tgt_mem e'.val.val e'.val.property, e'.property.2⟩⟩⟩
        (Subtype.ext (congrArg (fun z => z.val.val) hs')) ih
  have hb : F.Maps ((F.BadCore (K.toMarkedGraph mark)).cone ⟨⟨v, hv.1⟩, hv.2.2⟩) := by
    refine F.ofHom
      (G₁ := (F.BadCore (K.toMarkedGraph mark)).cone ⟨⟨v, hv.1⟩, hv.2.2⟩)
      (G₂ := ((K.coreOf F mark).toMarkedGraph mark).cone ⟨v, hv⟩)
      (fun x => ⟨⟨x.val.val.val, ⟨x.val.val.property, x.val.val.property, x.val.property⟩⟩,
        let ⟨p⟩ := x.property; ⟨hmap p⟩⟩)
      (fun e => ⟨⟨e.val.val.val, ⟨e.val.val.property,
        ⟨K.src_mem e.val.val.val e.val.val.property, e.val.property.1⟩,
        ⟨K.tgt_mem e.val.val.val e.val.val.property, e.val.property.2⟩⟩⟩,
        let ⟨p⟩ := e.property.1; ⟨hmap p⟩,
        let ⟨p⟩ := e.property.2; ⟨hmap p⟩⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm
  exact F.core_bad (G := K.toMarkedGraph mark) ⟨⟨v, hv.1⟩, hv.2.2⟩ hb

end Subgraph

/-! ### Intrinsic energy -/

section IntrinsicEnergy

/-- Vertex `v` has finite intrinsic `w_j`-energy in `K` if `- wt_j(p)` is uniformly bounded
over all finite paths `p` starting at `v`. -/
def HasFiniteEnergy {C : Type v} (K : LabeledGraph.{u, w_u, v} C)
    (w : ℕ → C → ℤ) (j : ℕ) (v : K.V) : Prop :=
  ∃ B : ℕ, ∀ (u : K.V) (p : K.Path v u), - p.weight w j ≤ (B : ℤ)

/-- When `v` has finite intrinsic `w_j`-energy, `intrinsicEnergyNat` is the least `B : ℕ`
bounding `- wt_j(p)` over all finite paths `p` from `v`. -/
noncomputable def intrinsicEnergyNat {C : Type v} (K : LabeledGraph.{u, w_u, v} C)
    (w : ℕ → C → ℤ) (j : ℕ) (v : K.V) (hfin : HasFiniteEnergy K w j v) : ℕ :=
  open Classical in Nat.find hfin

theorem neg_weight_le_intrinsicEnergyNat {C : Type v} {K : LabeledGraph.{u, w_u, v} C}
    {w : ℕ → C → ℤ} {j : ℕ} {v : K.V} (hfin : HasFiniteEnergy K w j v)
    (u : K.V) (p : K.Path v u) :
    - p.weight w j ≤ (intrinsicEnergyNat K w j v hfin : ℤ) := by
  classical
  exact Nat.find_spec hfin u p

/-- Finite intrinsic energy propagates along any finite path. -/
theorem hasFiniteEnergy_of_reachable {C : Type v} {K : LabeledGraph.{u, w_u, v} C}
    {w : ℕ → C → ℤ} {j : ℕ} {v u : K.V}
    (hfin : HasFiniteEnergy K w j v) (hvu : K.Reachable v u) :
    HasFiniteEnergy K w j u := by
  obtain ⟨B, hB⟩ := hfin
  obtain ⟨p⟩ := hvu
  refine ⟨(B + p.weight w j).toNat, fun x q => ?_⟩
  have h1 := hB x (p.append q)
  rw [LabeledGraph.Path.weight_append] at h1
  omega

/-- On any edge `e` from a finite-energy vertex, the intrinsic energy satisfies
the nonnegative `w_j`-potential inequality `h(tgt e) ≤ h(src e) + w_j(lbl e)`. -/
theorem intrinsicEnergyNat_potential {C : Type v} {K : LabeledGraph.{u, w_u, v} C}
    {w : ℕ → C → ℤ} {j : ℕ} (e : K.E)
    (hfin_s : HasFiniteEnergy K w j (K.src e))
    (hfin_t : HasFiniteEnergy K w j (K.tgt e)) :
    (intrinsicEnergyNat K w j (K.tgt e) hfin_t : ℤ) ≤
      (intrinsicEnergyNat K w j (K.src e) hfin_s : ℤ) + w j (K.lbl e) := by
  classical
  have h1step := neg_weight_le_intrinsicEnergyNat hfin_s (K.tgt e) (.cons e rfl (.nil _))
  simp only [LabeledGraph.Path.weight_cons, LabeledGraph.Path.weight_nil, add_zero] at h1step
  let B' : ℕ := ((intrinsicEnergyNat K w j (K.src e) hfin_s : ℤ) + w j (K.lbl e)).toNat
  have hB'_bound : ∀ (x : K.V) (q : K.Path (K.tgt e) x), - q.weight w j ≤ (B' : ℤ) := by
    intro x q
    have hq := neg_weight_le_intrinsicEnergyNat hfin_s x (.cons e rfl q)
    simp only [LabeledGraph.Path.weight_cons] at hq
    omega
  have hle : intrinsicEnergyNat K w j (K.tgt e) hfin_t ≤ B' := Nat.find_min' hfin_t hB'_bound
  omega

/-- From an infinite-energy vertex, there are paths of arbitrarily negative `w_j`-weight. -/
theorem exists_neg_path_of_not_finiteEnergy {C : Type v} {K : LabeledGraph.{u, w_u, v} C}
    {w : ℕ → C → ℤ} {j : ℕ} {v : K.V}
    (hinf : ¬ HasFiniteEnergy K w j v) (b : ℤ) :
    ∃ (u : K.V) (p : K.Path v u), p.weight w j ≤ b := by
  let B : ℕ := (-b).toNat
  have hnotB : ¬ ∀ (u : K.V) (p : K.Path v u), - p.weight w j ≤ (B : ℤ) :=
    fun h => hinf ⟨B, h⟩
  push Not at hnotB
  obtain ⟨u, p, hgt⟩ := hnotB
  exact ⟨u, p, by omega⟩

end IntrinsicEnergy

/-! ### Fair diagonalization -/

section FairDiagonalization

/-- Append a single element at the end of a `Fin k`-indexed family. -/
def snocFin {α : Sort*} {k : ℕ} (f : Fin k → α) (a : α) (r : Fin (k + 1)) : α :=
  if h : r.val < k then f ⟨r.val, h⟩ else a

/-- Marker function determined by frozen potentials `(frozenH, frozenQ)`. -/
def stageMark {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {k : ℕ}
    (frozenH : Fin k → G.V → ℕ) (frozenQ : Fin k → ℕ)
    (e : G.E) (r : Fin k) : Prop :=
  frozenH r (G.tgt e) = frozenQ r

/-- Stage state for the fair diagonalization construction. -/
structure DiagonalStage {C : Type v} (G : LabeledGraph.{u, w_u, v} C)
    (w : ℕ → C → ℤ) (v₀ : G.V) (F : MarkedMaps.{u, w_u, v} C) where
  curV : G.V
  pref : G.Path v₀ curV
  K : Subgraph G
  k : ℕ
  actIdx : Fin k → ℕ
  frozenH : Fin k → G.V → ℕ
  frozenQ : Fin k → ℕ
  hcur : K.VSub curV
  hreach : ∀ u (hu : K.VSub u), K.toLabeledGraph.Reachable ⟨curV, hcur⟩ ⟨u, hu⟩
  hbound : ∀ r : Fin k, ∀ u, K.VSub u → frozenQ r ≤ frozenH r u
  htight : ∀ r : Fin k, ∀ e, K.ESub e →
    (frozenH r (G.src e) : ℤ) + w (actIdx r) (G.lbl e) = (frozenH r (G.tgt e) : ℤ)
  hbad : ∀ u (hu : K.VSub u),
    ¬ F.Maps ((K.toMarkedGraph (stageMark frozenH frozenQ)).cone ⟨u, hu⟩)

/-- The energy-specific slice-gluing closure rule needed by the fair diagonal. -/
def SlicesClose {C : Type v} (F : MarkedMaps.{u, w_u, v} C) (w : ℕ → C → ℤ) : Prop :=
  ∀ {k} (G : MarkedGraph.{u, w_u, v} C k) (i : ℕ) (h : G.V → ℕ),
    (∀ e, (h (G.tgt e) : ℤ) ≤ (h (G.src e) : ℤ) + w i (G.lbl e)) →
    (∀ q, F.Maps (tightThresholdGraph w G i h q)) → F.Maps G

/-- One stage transition `(st, s) ↦ (st', seg)` in the fair diagonalization construction. -/
noncomputable def diagonalStep {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {w : ℕ → C → ℤ} {v₀ : G.V} (F : MarkedMaps.{u, w_u, v} C) (close : SlicesClose F w)
    (st : DiagonalStage G w v₀ F) (s : ℕ) :
    Σ' (st' : DiagonalStage G w v₀ F) (seg : G.Path st.curV st'.curV),
      st'.pref = st.pref.append seg ∧
      0 < seg.length ∧
      (∀ e ∈ seg.edges, st.K.ESub e) ∧
      st'.K.Sub st.K ∧
      (∃ hk : st.k ≤ st'.k, ∀ r : Fin st.k,
        st'.actIdx (Fin.castLE hk r) = st.actIdx r ∧
        st'.frozenH (Fin.castLE hk r) = st.frozenH r ∧
        st'.frozenQ (Fin.castLE hk r) = st.frozenQ r) ∧
      (∀ r : Fin st.k, ∃ e ∈ seg.edges, st.frozenH r (G.tgt e) = st.frozenQ r) ∧
      ((∃ r : Fin st'.k, st'.actIdx r = (Nat.unpair s).1) ∨
        st'.pref.weight w (Nat.unpair s).1 ≤ 0) := by
  classical
  have hround := F.marker_round (B := st.K.toMarkedGraph (stageMark st.frozenH st.frozenQ))
    (fun u => st.hbad u.val u.property) ⟨st.curV, st.hcur⟩
  let u₁ : st.K.toLabeledGraph.V := Classical.choose hround
  let p₁_spec := Classical.choose_spec hround
  let p₁K : st.K.toLabeledGraph.Path ⟨st.curV, st.hcur⟩ u₁ := Classical.choose p₁_spec
  have hp₁_prop := Classical.choose_spec p₁_spec
  have hp₁_pos : 0 < p₁K.length := hp₁_prop.1
  have hp₁_cov : ∀ r : Fin st.k, ∃ e ∈ p₁K.edges, st.frozenH r (G.tgt e.val) = st.frozenQ r :=
    hp₁_prop.2
  let ρ₁ : G.Path st.curV u₁.val := Subgraph.liftPath p₁K
  have hρ₁_pos : 0 < ρ₁.length := by
    dsimp only [ρ₁]
    rw [Subgraph.liftPath_length]
    exact hp₁_pos
  have hρ₁_sub : ∀ e ∈ ρ₁.edges, st.K.ESub e := fun e he => Subgraph.liftPath_mem_ESub p₁K he
  have hρ₁_cov : ∀ r : Fin st.k, ∃ e ∈ ρ₁.edges, st.frozenH r (G.tgt e) = st.frozenQ r := by
    intro r
    obtain ⟨e, he_mem, he_mark⟩ := hp₁_cov r
    refine ⟨e.val, ?_, he_mark⟩
    exact (Subgraph.liftPath_edges p₁K).symm ▸ List.mem_map.mpr ⟨e, he_mem, rfl⟩
  let K₁ : Subgraph G := st.K.cone u₁.val u₁.property
  have hK₁_sub : K₁.Sub st.K := st.K.cone_sub u₁.val u₁.property
  have hu₁_K₁ : K₁.VSub u₁.val := st.K.cone_self u₁.val u₁.property
  have hK₁_reach : ∀ x (hx : K₁.VSub x), K₁.toLabeledGraph.Reachable ⟨u₁.val, hu₁_K₁⟩ ⟨x, hx⟩ :=
    fun x hx => st.K.cone_all_reachable u₁.val u₁.property x hx
  have hK₁_bad : ∀ x (hx : K₁.VSub x),
      ¬ F.Maps ((K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)).cone ⟨x, hx⟩) :=
    fun x hx => Subgraph.cone_preserves_badness F st.K _ st.hbad u₁.val u₁.property x hx
  let j : ℕ := (Nat.unpair s).1
  by_cases hact : ∃ r : Fin st.k, st.actIdx r = j
  · let st' : DiagonalStage G w v₀ F :=
      { curV := u₁.val
        pref := st.pref.append ρ₁
        K := K₁
        k := st.k
        actIdx := st.actIdx
        frozenH := st.frozenH
        frozenQ := st.frozenQ
        hcur := hu₁_K₁
        hreach := hK₁_reach
        hbound := fun r u hu => st.hbound r u (hK₁_sub.1 u hu)
        htight := fun r e he => st.htight r e (hK₁_sub.2 e he)
        hbad := hK₁_bad }
    exact ⟨st', ρ₁, rfl, hρ₁_pos, hρ₁_sub, hK₁_sub,
      ⟨le_rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, hρ₁_cov, Or.inl hact⟩
  · by_cases hfin : HasFiniteEnergy K₁.toLabeledGraph w j ⟨u₁.val, hu₁_K₁⟩
    · have hfin_all : ∀ x (hx : K₁.VSub x), HasFiniteEnergy K₁.toLabeledGraph w j ⟨x, hx⟩ :=
        fun x hx => hasFiniteEnergy_of_reachable hfin (hK₁_reach x hx)
      let h_pot : G.V → ℕ := fun x =>
        if hx : K₁.VSub x then intrinsicEnergyNat K₁.toLabeledGraph w j ⟨x, hx⟩ (hfin_all x hx)
        else 0
      have hh_pot : ∀ e : (K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)).E,
          (h_pot ((K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)).tgt e).val : ℤ) ≤
            (h_pot ((K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)).src e).val : ℤ) +
              w j ((K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)).lbl e) := by
        intro e
        have hs : K₁.VSub (G.src e.val) := K₁.src_mem e.val e.property
        have ht : K₁.VSub (G.tgt e.val) := K₁.tgt_mem e.val e.property
        simp only [Subgraph.toLabeledGraph, h_pot, hs, ht, ↓reduceDIte]
        exact intrinsicEnergyNat_potential (K := K₁.toLabeledGraph) e
          (hfin_all (G.src e.val) hs) (hfin_all (G.tgt e.val) ht)
      have hK₁_isBad : ¬ F.Maps (K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)) := by
        intro hm
        apply hK₁_bad u₁.val hu₁_K₁
        exact F.ofHom
          (G₁ := (K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)).cone ⟨u₁.val, hu₁_K₁⟩)
          (G₂ := K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ))
          (fun x => x.val) (fun e => e.val)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm
      have hbad_q : ∃ q, ¬ F.Maps (tightThresholdGraph w
          (K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)) j (fun x => h_pot x.val) q) := by
        by_contra! hall
        exact hK₁_isBad (close _ j _ hh_pot hall)
      let q : ℕ := Classical.choose hbad_q
      have hq_bad_mg : ¬ F.Maps (tightThresholdGraph w
          (K₁.toMarkedGraph (stageMark st.frozenH st.frozenQ)) j (fun x => h_pot x.val) q) :=
        Classical.choose_spec hbad_q
      let actIdx' : Fin (st.k + 1) → ℕ := snocFin st.actIdx j
      let frozenH' : Fin (st.k + 1) → G.V → ℕ := snocFin st.frozenH h_pot
      let frozenQ' : Fin (st.k + 1) → ℕ := snocFin st.frozenQ q
      have hmark_eq : stageMark frozenH' frozenQ' =
          Subgraph.extendMark (stageMark st.frozenH st.frozenQ) h_pot q := by
        funext e r
        dsimp only [stageMark, Subgraph.extendMark, frozenH', frozenQ', snocFin]
        split_ifs <;> rfl
      let Hq : Subgraph G := K₁.tightThreshold w j h_pot q
      have hHq_sub_K₁ : Hq.Sub K₁ := K₁.tightThreshold_sub w j h_pot q
      have hHq_bad : ¬ F.Maps (Hq.toMarkedGraph (stageMark frozenH' frozenQ')) := by
        rw [hmark_eq]
        intro hm
        exact hq_bad_mg ((Subgraph.maps_tightThreshold_iff F w K₁ _ j h_pot q).mp hm)
      let B : Subgraph G := Hq.coreOf F (stageMark frozenH' frozenQ')
      have hB_sub_Hq : B.Sub Hq := Hq.core_sub F (stageMark frozenH' frozenQ')
      have hB_ne := Subgraph.core_nonempty F Hq (stageMark frozenH' frozenQ') hHq_bad
      let b : G.V := Classical.choose hB_ne
      have hb_B : B.VSub b := Classical.choose_spec hB_ne
      have hb_K₁ : K₁.VSub b := hHq_sub_K₁.1 b (hB_sub_Hq.1 b hb_B)
      let p₂K : K₁.toLabeledGraph.Path ⟨u₁.val, hu₁_K₁⟩ ⟨b, hb_K₁⟩ :=
        Classical.choice (hK₁_reach b hb_K₁)
      let ρ₂ : G.Path u₁.val b := Subgraph.liftPath p₂K
      let K₂ : Subgraph G := B.cone b hb_B
      have hK₂_sub_B : K₂.Sub B := B.cone_sub b hb_B
      have hK₂_sub_Hq : K₂.Sub Hq := hK₂_sub_B.trans hB_sub_Hq
      have hK₂_sub_K₁ : K₂.Sub K₁ := hK₂_sub_Hq.trans hHq_sub_K₁
      have hK₂_sub : K₂.Sub st.K := hK₂_sub_K₁.trans hK₁_sub
      let seg : G.Path st.curV b := ρ₁.append ρ₂
      let st' : DiagonalStage G w v₀ F :=
        { curV := b
          pref := st.pref.append seg
          K := K₂
          k := st.k + 1
          actIdx := actIdx'
          frozenH := frozenH'
          frozenQ := frozenQ'
          hcur := B.cone_self b hb_B
          hreach := fun x hx => B.cone_all_reachable b hb_B x hx
          hbound := fun r x hx => by
            dsimp only [frozenH', frozenQ', snocFin]
            split_ifs with hr
            · exact st.hbound ⟨r.val, hr⟩ x (hK₂_sub.1 x hx)
            · exact (hK₂_sub_Hq.1 x hx).2
          htight := fun r e he => by
            dsimp only [actIdx', frozenH', snocFin]
            split_ifs with hr
            · exact st.htight ⟨r.val, hr⟩ e (hK₂_sub.2 e he)
            · exact (hK₂_sub_Hq.2 e he).2.2.2
          hbad := fun x hx =>
            Subgraph.cone_preserves_badness F B (stageMark frozenH' frozenQ')
              (fun y hy => Subgraph.core_cone_bad F Hq _ y hy) b hb_B x hx }
      refine ⟨st', seg, rfl, ?_, ?_, hK₂_sub, ?_, ?_, Or.inl ⟨Fin.last st.k, ?_⟩⟩
      · simp [seg]; omega
      · intro e he
        simp only [seg, LabeledGraph.Path.edges_append, List.mem_append] at he
        rcases he with h1 | h2
        · exact hρ₁_sub e h1
        · exact hK₁_sub.2 e (Subgraph.liftPath_mem_ESub p₂K h2)
      · refine ⟨Nat.le_succ st.k, fun r => ?_⟩
        simp [st', actIdx', frozenH', frozenQ', snocFin, r.isLt]
      · intro r
        obtain ⟨e, he_mem, he_mark⟩ := hρ₁_cov r
        exact ⟨e, by simp [seg, he_mem], he_mark⟩
      · simp [st', actIdx', snocFin, j]
    · let target : ℤ := - (st.pref.append ρ₁).weight w j
      have hdive := exists_neg_path_of_not_finiteEnergy hfin target
      let u₂ : K₁.toLabeledGraph.V := Classical.choose hdive
      let p₂K : K₁.toLabeledGraph.Path ⟨u₁.val, hu₁_K₁⟩ u₂ :=
        Classical.choose (Classical.choose_spec hdive)
      have hp₂_wt : p₂K.weight w j ≤ target := Classical.choose_spec (Classical.choose_spec hdive)
      let ρ₂ : G.Path u₁.val u₂.val := Subgraph.liftPath p₂K
      let seg : G.Path st.curV u₂.val := ρ₁.append ρ₂
      let K₂ : Subgraph G := K₁.cone u₂.val u₂.property
      have hK₂_sub_K₁ : K₂.Sub K₁ := K₁.cone_sub u₂.val u₂.property
      have hK₂_sub : K₂.Sub st.K := hK₂_sub_K₁.trans hK₁_sub
      let st' : DiagonalStage G w v₀ F :=
        { curV := u₂.val
          pref := st.pref.append seg
          K := K₂
          k := st.k
          actIdx := st.actIdx
          frozenH := st.frozenH
          frozenQ := st.frozenQ
          hcur := K₁.cone_self u₂.val u₂.property
          hreach := fun x hx => K₁.cone_all_reachable u₂.val u₂.property x hx
          hbound := fun r x hx => st.hbound r x (hK₂_sub.1 x hx)
          htight := fun r e he => st.htight r e (hK₂_sub.2 e he)
          hbad := fun x hx =>
            Subgraph.cone_preserves_badness F K₁ _ hK₁_bad u₂.val u₂.property x hx }
      refine ⟨st', seg, rfl, ?_, ?_, hK₂_sub, ⟨le_rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, ?_, Or.inr ?_⟩
      · simp [seg]; omega
      · intro e he
        simp only [seg, LabeledGraph.Path.edges_append, List.mem_append] at he
        rcases he with h1 | h2
        · exact hρ₁_sub e h1
        · exact hK₁_sub.2 e (Subgraph.liftPath_mem_ESub p₂K h2)
      · intro r
        obtain ⟨e, he_mem, he_mark⟩ := hρ₁_cov r
        exact ⟨e, by simp [seg, he_mem], he_mark⟩
      · dsimp only [st', seg]
        rw [LabeledGraph.Path.weight_append, LabeledGraph.Path.weight_append]
        have h1 : (st.pref.append ρ₁).weight w j = st.pref.weight w j + ρ₁.weight w j :=
          LabeledGraph.Path.weight_append w j st.pref ρ₁
        have h2 : ρ₂.weight w j = p₂K.weight w j := Subgraph.liftPath_weight w j p₂K
        dsimp only [target, j] at hp₂_wt h1 h2
        omega

theorem right_le_natPair (a b : ℕ) : b ≤ Nat.pair a b := by
  simp only [Nat.pair]
  split_ifs
  · have hsq : b ≤ b * b := Nat.le_mul_self b
    omega
  · omega

/-- The fair diagonal applies to any family of marked maps closed under tight slices. -/
theorem fair_diagonal {C : Type v} {w : ℕ → C → ℤ}
    (F : MarkedMaps.{u, w_u, v} C) (close : SlicesClose F w)
    (G : LabeledGraph.{u, w_u, v} C) (hsat : G.SatisfiesWExists w) :
    F.Maps G.withZeroMarks := by
  classical
  by_contra hbad_G
  let zmark : G.E → Fin 0 → Prop := stageMark Fin.elim0 Fin.elim0
  have hbad_top : ¬ F.Maps ((Subgraph.top G).toMarkedGraph zmark) := by
    intro hm
    exact hbad_G (F.ofHom (G₁ := G.withZeroMarks)
      (G₂ := (Subgraph.top G).toMarkedGraph zmark)
      (fun v => ⟨v, trivial⟩) (fun e => ⟨e, trivial⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => funext fun r => Fin.elim0 r) hm)
  let B₀ : Subgraph G := (Subgraph.top G).coreOf F zmark
  obtain ⟨v₀, hv₀⟩ := Subgraph.core_nonempty F (Subgraph.top G) zmark hbad_top
  let K₀ : Subgraph G := B₀.cone v₀ hv₀
  let st₀ : DiagonalStage G w v₀ F :=
    { curV := v₀
      pref := .nil v₀
      K := K₀
      k := 0
      actIdx := Fin.elim0
      frozenH := Fin.elim0
      frozenQ := Fin.elim0
      hcur := B₀.cone_self v₀ hv₀
      hreach := fun x hx => B₀.cone_all_reachable v₀ hv₀ x hx
      hbound := fun r => Fin.elim0 r
      htight := fun r => Fin.elim0 r
      hbad := fun x hx =>
        Subgraph.cone_preserves_badness F B₀ zmark
          (fun y hy => Subgraph.core_cone_bad F (Subgraph.top G) zmark y hy)
          v₀ hv₀ x hx }
  let step := diagonalStep F close (v₀ := v₀)
  let st : ℕ → DiagonalStage G w v₀ F := fun s => Nat.rec st₀ (fun n acc => (step acc n).1) s
  let seg : ∀ s, G.Path (st s).curV (st (s + 1)).curV := fun s => (step (st s) s).2.1
  have hstep_pref : ∀ s, (st (s + 1)).pref = (st s).pref.append (seg s) :=
    fun s => (step (st s) s).2.2.1
  have hstep_pos : ∀ s, 0 < (seg s).length :=
    fun s => (step (st s) s).2.2.2.1
  have hstep_esub : ∀ s, ∀ e ∈ (seg s).edges, (st s).K.ESub e :=
    fun s => (step (st s) s).2.2.2.2.1
  have hstep_Ksub : ∀ s, (st (s + 1)).K.Sub (st s).K :=
    fun s => (step (st s) s).2.2.2.2.2.1
  have hstep_keep : ∀ s, ∃ hk : (st s).k ≤ (st (s + 1)).k, ∀ r : Fin (st s).k,
      (st (s + 1)).actIdx (Fin.castLE hk r) = (st s).actIdx r ∧
      (st (s + 1)).frozenH (Fin.castLE hk r) = (st s).frozenH r ∧
      (st (s + 1)).frozenQ (Fin.castLE hk r) = (st s).frozenQ r :=
    fun s => (step (st s) s).2.2.2.2.2.2.1
  have hstep_cov : ∀ s, ∀ r : Fin (st s).k,
      ∃ e ∈ (seg s).edges, (st s).frozenH r (G.tgt e) = (st s).frozenQ r :=
    fun s => (step (st s) s).2.2.2.2.2.2.2.1
  have hstep_fair : ∀ s,
      (∃ r : Fin (st (s + 1)).k, (st (s + 1)).actIdx r = (Nat.unpair s).1) ∨
      (st (s + 1)).pref.weight w (Nat.unpair s).1 ≤ 0 :=
    fun s => (step (st s) s).2.2.2.2.2.2.2.2
  have hlen_step : ∀ s, (st (s + 1)).pref.length = (st s).pref.length + (seg s).length := by
    intro s; rw [hstep_pref s, LabeledGraph.Path.length_append]
  have hlen_mono : ∀ {s t : ℕ}, s ≤ t → (st s).pref.length ≤ (st t).pref.length := by
    intro s t hst
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have h1 := ih (Nat.le_add_right s d)
      have h2 := hlen_step (s + d)
      rw [← Nat.add_assoc]
      omega
  have hlen_ge : ∀ s, s ≤ (st s).pref.length := by
    intro s
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      have hp := hstep_pos s
      rw [hlen_step s]
      omega
  have hK_mono : ∀ {s t : ℕ}, s ≤ t → (st t).K.Sub (st s).K := by
    intro s t hst
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => exact Subgraph.Sub.refl _
    | succ d ih => exact (hstep_Ksub (s + d)).trans (ih (Nat.le_add_right s d))
  have hkeep_mono : ∀ {s t : ℕ}, s ≤ t → ∃ hk : (st s).k ≤ (st t).k, ∀ r : Fin (st s).k,
      (st t).actIdx (Fin.castLE hk r) = (st s).actIdx r ∧
      (st t).frozenH (Fin.castLE hk r) = (st s).frozenH r ∧
      (st t).frozenQ (Fin.castLE hk r) = (st s).frozenQ r := by
    intro s t hst
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => exact ⟨le_rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    | succ d ih =>
      obtain ⟨hk₁, h₁⟩ := ih (Nat.le_add_right s d)
      obtain ⟨hk₂, h₂⟩ := hstep_keep (s + d)
      refine ⟨le_trans hk₁ hk₂, fun r => ?_⟩
      have hcast : Fin.castLE (le_trans hk₁ hk₂) r = Fin.castLE hk₂ (Fin.castLE hk₁ r) := rfl
      rw [hcast]
      exact ⟨(h₂ _).1.trans (h₁ r).1, (h₂ _).2.1.trans (h₁ r).2.1, (h₂ _).2.2.trans (h₁ r).2.2⟩
  have hnthEdge_mono : ∀ {s t n : ℕ} (hst : s ≤ t) (hn : n < (st s).pref.length),
      (st t).pref.nthEdge n (lt_of_lt_of_le hn (hlen_mono hst)) = (st s).pref.nthEdge n hn := by
    intro s t n hst hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => rfl
    | succ d ih =>
      have hnd : n < (st (s + d)).pref.length :=
        lt_of_lt_of_le hn (hlen_mono (Nat.le_add_right s d))
      have h1 : (st (s + d + 1)).pref.nthEdge n (lt_of_lt_of_le hnd (hlen_mono (Nat.le_succ _))) =
          (st (s + d)).pref.nthEdge n hnd := by
        have hc := LabeledGraph.Path.nthEdge_congr_path (hstep_pref (s + d))
          (lt_of_lt_of_le hnd (hlen_mono (Nat.le_succ _))) (by simp; omega)
        exact hc.trans (LabeledGraph.Path.nthEdge_append_left (st (s + d)).pref (seg (s + d)) n hnd)
      exact h1.trans (ih (Nat.le_add_right s d))
  have hnthVertex_mono : ∀ {s t n : ℕ} (hst : s ≤ t) (hn : n ≤ (st s).pref.length),
      (st t).pref.nthVertex n (le_trans hn (hlen_mono hst)) = (st s).pref.nthVertex n hn := by
    intro s t n hst hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    induction d with
    | zero => rfl
    | succ d ih =>
      have hnd : n ≤ (st (s + d)).pref.length :=
        le_trans hn (hlen_mono (Nat.le_add_right s d))
      have h1 : (st (s + d + 1)).pref.nthVertex n
            (le_trans hnd (hlen_mono (Nat.le_succ _))) =
          (st (s + d)).pref.nthVertex n hnd := by
        have hc := LabeledGraph.Path.nthVertex_congr_path (hstep_pref (s + d))
          (le_trans hnd (hlen_mono (Nat.le_succ _))) (by simp; omega)
        exact hc.trans
          (LabeledGraph.Path.nthVertex_append_left (st (s + d)).pref (seg (s + d)) n hnd)
      exact h1.trans (ih (Nat.le_add_right s d))
  let π : G.InfinitePath :=
    { v := fun n => (st (n + 1)).pref.nthVertex n (by have := hlen_ge (n + 1); omega)
      e := fun n => (st (n + 1)).pref.nthEdge n (by have := hlen_ge (n + 1); omega)
      hsrc := fun n => (st (n + 1)).pref.src_nthEdge n (by have := hlen_ge (n + 1); omega)
      htgt := fun n => by
        have h1 := (st (n + 1)).pref.tgt_nthEdge n (by have := hlen_ge (n + 1); omega)
        have h2 := hnthVertex_mono (s := n + 1) (t := n + 2) (Nat.le_succ _)
          (n := n + 1) (by have := hlen_ge (n + 1); omega)
        exact h1.trans h2.symm }
  let labels : ℕ → C := fun n => G.lbl (π.e n)
  have hπ_edge_eq : ∀ s n (hn : n < (st s).pref.length), π.e n = (st s).pref.nthEdge n hn := by
    intro s n hn
    by_cases hle : n + 1 ≤ s
    · exact (hnthEdge_mono hle (by have := hlen_ge (n + 1); omega)).symm
    · have hsle : s ≤ n + 1 := by omega
      exact hnthEdge_mono hsle hn
  have hπ_seg_edge : ∀ s m (hm : m < (seg s).length),
      π.e ((st s).pref.length + m) = (seg s).nthEdge m hm := by
    intro s m hm
    have hlt : (st s).pref.length + m < (st (s + 1)).pref.length := by rw [hlen_step]; omega
    rw [hπ_edge_eq (s + 1) _ hlt]
    have hc := LabeledGraph.Path.nthEdge_congr_path (hstep_pref s) hlt (by simp; omega)
    exact hc.trans (LabeledGraph.Path.nthEdge_append_right (st s).pref (seg s) m hm)
  have hπ_tail_esub : ∀ s₀ n, (st s₀).pref.length ≤ n → (st s₀).K.ESub (π.e n) := by
    intro s₀ n hn
    have hex : ∃ s, n < (st (s + 1)).pref.length := ⟨n, by have := hlen_ge (n + 1); omega⟩
    let s := Nat.find hex
    have hs_lt : n < (st (s + 1)).pref.length := Nat.find_spec hex
    have hs_ge : (st s).pref.length ≤ n := by
      cases hs_eq : s with
      | zero => simp [st, st₀]
      | succ s' =>
        have hlt_s : s' < Nat.find hex := by
          change s' < s; rw [hs_eq]; exact Nat.lt_succ_self s'
        have hmin := Nat.find_min hex hlt_s
        omega
    have hs_ge_s₀ : s₀ ≤ s := by
      by_contra hlt
      have hle : s + 1 ≤ s₀ := by omega
      have hlen_le := hlen_mono hle
      omega
    let m := n - (st s).pref.length
    have hm_lt : m < (seg s).length := by rw [hlen_step] at hs_lt; omega
    have hn_eq : n = (st s).pref.length + m := by omega
    rw [hn_eq, hπ_seg_edge s m hm_lt]
    exact (hK_mono hs_ge_s₀).2 _ (hstep_esub s _ ((seg s).nthEdge_mem_edges m hm_lt))
  obtain ⟨j, hj_inf⟩ := hsat π
  by_cases hact_ever : ∃ (s₀ : ℕ) (r₀ : Fin (st s₀).k), (st s₀).actIdx r₀ = j
  · obtain ⟨s₀, r₀, hr₀⟩ := hact_ever
    let H₀ := (st s₀).frozenH r₀
    let Q₀ := (st s₀).frozenQ r₀
    let t₀ := (st s₀).pref.length
    have hinv : ∀ d : ℕ,
        partialSum w labels j (t₀ + d) - (H₀ (π.v (t₀ + d)) : ℤ) =
          partialSum w labels j t₀ - (H₀ (π.v t₀) : ℤ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep_es : (st s₀).K.ESub (π.e (t₀ + d)) := hπ_tail_esub s₀ (t₀ + d) (by omega)
        have htight_e : (H₀ (π.v (t₀ + d)) : ℤ) + w j (G.lbl (π.e (t₀ + d))) =
            (H₀ (π.v (t₀ + d + 1)) : ℤ) := by
          have ht := (st s₀).htight r₀ (π.e (t₀ + d)) hstep_es
          rwa [hr₀, π.hsrc, π.htgt] at ht
        change partialSum w labels j (t₀ + d + 1) - (H₀ (π.v (t₀ + d + 1)) : ℤ) = _
        have hps' : partialSum w labels j (t₀ + d + 1) =
            partialSum w labels j (t₀ + d) + w j (G.lbl (π.e (t₀ + d))) :=
          partialSum_succ w labels j (t₀ + d)
        omega
    let C₀ : ℤ := partialSum w labels j t₀ - (H₀ (π.v t₀) : ℤ)
    let B : ℕ := (C₀ + (Q₀ : ℤ) + 1).toNat
    obtain ⟨N, hN⟩ := hj_inf B
    let s := max s₀ N
    have hs_ge_s₀ : s₀ ≤ s := le_max_left s₀ N
    obtain ⟨hk, hkeep⟩ := hkeep_mono hs_ge_s₀
    let r_s : Fin (st s).k := Fin.castLE hk r₀
    obtain ⟨e_hit, he_mem, he_hit⟩ := hstep_cov s r_s
    rw [(hkeep r₀).2.1, (hkeep r₀).2.2] at he_hit
    obtain ⟨m, hm_lt, hm_eq⟩ := (seg s).exists_nthEdge_of_mem he_mem
    let idx := (st s).pref.length + m
    have hidx_ge_t₀ : t₀ ≤ idx + 1 := by
      have := hlen_mono hs_ge_s₀
      omega
    have hidx_ge_N : N ≤ idx + 1 := by
      have := hlen_ge s
      have : N ≤ s := le_max_right s₀ N
      omega
    have hvert_hit : H₀ (π.v (idx + 1)) = Q₀ := by
      rw [← π.htgt idx, hπ_seg_edge s m hm_lt, hm_eq]
      exact he_hit
    have hsum_eq := hinv (idx + 1 - t₀)
    have hadd : t₀ + (idx + 1 - t₀) = idx + 1 := by omega
    rw [hadd, hvert_hit] at hsum_eq
    have hbig : (B : ℤ) ≤ partialSum w labels j (idx + 1) := hN (idx + 1) hidx_ge_N
    dsimp only [C₀, B] at hbig hsum_eq
    omega
  · push Not at hact_ever
    obtain ⟨N, hN⟩ := hj_inf 1
    let s := Nat.pair j N
    have hpair_j : (Nat.unpair s).1 = j := by simp [s]
    have hN_le_s : N ≤ s := right_le_natPair j N
    rcases hstep_fair s with ⟨r, hr⟩ | hwt_le
    · rw [hpair_j] at hr
      exact hact_ever (s + 1) r hr
    · rw [hpair_j] at hwt_le
      have hlen_ge_N : N ≤ (st (s + 1)).pref.length := by
        have := hlen_ge (s + 1); omega
      have hps_eq : partialSum w labels j (st (s + 1)).pref.length =
          (st (s + 1)).pref.weight w j := by
        apply partialSum_eq_path_weight
        intro n hn
        change G.lbl (π.e n) = G.lbl ((st (s + 1)).pref.nthEdge n hn)
        rw [hπ_edge_eq (s + 1) n hn]
      have hbig : ((1 : ℕ) : ℤ) ≤ partialSum w labels j (st (s + 1)).pref.length :=
        hN (st (s + 1)).pref.length hlen_ge_N
      omega

end FairDiagonalization

end PositionalUnions
