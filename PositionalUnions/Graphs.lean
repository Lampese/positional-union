module

public import PositionalUnions.Weights

/-!
# Labelled Multigraphs, Marked Graphs, Tight Slices, and Persistent Bad Cores

Core graph structures shared by the finite-list positionality proof (Appendix A)
and the game-arena strategy compression module:
* `LabeledGraph C`, finite paths (`Path`), reachability, infinite paths (`InfinitePath`),
  induced subgraphs, and reachable cones.
* `MarkedGraph C k` and tight threshold subgraphs `tightThresholdGraph`.
* `MarkedMaps C`: abstract family of marked-graph maps supporting persistent bad cores
  and finite marker-visit rounds.
-/

@[expose] public section

universe u w_u v

namespace PositionalUnions

/-! ### Labelled directed multigraphs -/

/-- A labelled directed multigraph with edge labels in `C`. -/
structure LabeledGraph (C : Type v) where
  V : Type u
  E : Type w_u
  src : E → V
  tgt : E → V
  lbl : E → C

namespace LabeledGraph

/-- Finite directed path from `x` to `y` in `G`. -/
inductive Path {C : Type v} (G : LabeledGraph.{u, w_u, v} C) : G.V → G.V → Type (max u w_u)
  | nil (x : G.V) : Path G x x
  | cons {x y : G.V} (e : G.E) (hs : G.src e = x) (p : Path G (G.tgt e) y) : Path G x y

def Path.length {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V}, G.Path x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ p => p.length + 1

def Path.append {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y z : G.V}, G.Path x y → G.Path y z → G.Path x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e hs p, q => .cons e hs (p.append q)

@[simp] theorem Path.length_nil {C : Type v} {G : LabeledGraph.{u, w_u, v} C} (x : G.V) :
    (Path.nil x : G.Path x x).length = 0 := rfl

@[simp] theorem Path.length_cons {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} (e : G.E) (hs : G.src e = x) (p : G.Path (G.tgt e) y) :
    (Path.cons e hs p).length = p.length + 1 := rfl

@[simp] theorem Path.length_append {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y z : G.V} (p : G.Path x y) (q : G.Path y z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [Path.append]
  | cons e hs p ih => simp [Path.append, ih]; omega

def Path.edges {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V}, G.Path x y → List G.E
  | _, _, .nil _ => []
  | _, _, .cons e _ p => e :: p.edges

@[simp] theorem Path.edges_nil {C : Type v} {G : LabeledGraph.{u, w_u, v} C} (x : G.V) :
    (Path.nil x : G.Path x x).edges = [] := rfl

@[simp] theorem Path.edges_cons {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} (e : G.E) (hs : G.src e = x) (p : G.Path (G.tgt e) y) :
    (Path.cons e hs p).edges = e :: p.edges := rfl

@[simp] theorem Path.edges_append {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y z : G.V} (p : G.Path x y) (q : G.Path y z) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil _ => rfl
  | cons e hs p ih => simp [Path.append, ih]

@[simp] theorem Path.length_edges {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} (p : G.Path x y) : p.edges.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons e hs p ih => simp [ih]

def Path.weight {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (w : ℕ → C → ℤ) (i : ℕ) : ∀ {x y : G.V}, G.Path x y → ℤ
  | _, _, .nil _ => 0
  | _, _, .cons e _ p => w i (G.lbl e) + p.weight w i

@[simp] theorem Path.weight_nil {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (w : ℕ → C → ℤ) (i : ℕ) (x : G.V) :
    (Path.nil x : G.Path x x).weight w i = 0 := rfl

@[simp] theorem Path.weight_cons {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (w : ℕ → C → ℤ) (i : ℕ) {x y : G.V} (e : G.E) (hs : G.src e = x)
    (p : G.Path (G.tgt e) y) :
    (Path.cons e hs p).weight w i = w i (G.lbl e) + p.weight w i := rfl

theorem Path.weight_append {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (w : ℕ → C → ℤ) (i : ℕ) {x y z : G.V} (p : G.Path x y) (q : G.Path y z) :
    (p.append q).weight w i = p.weight w i + q.weight w i := by
  induction p with
  | nil _ => simp [Path.append]
  | cons e hs p ih => simp [Path.append, ih]; omega

theorem Path.weight_eq_listWeight {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    (w : ℕ → C → ℤ) (i : ℕ) {x y : G.V} (p : G.Path x y) :
    p.weight w i = listWeight w i (p.edges.map G.lbl) := by
  induction p with
  | nil _ => rfl
  | cons e hs p ih => simp [ih]

/-- Last edge of a positive-length path. -/
def Path.lastEdge {C : Type v} {G : LabeledGraph.{u, w_u, v} C} :
    ∀ {x y : G.V} (p : G.Path x y), 0 < p.length → G.E
  | _, _, .nil _, h => absurd h (lt_irrefl 0)
  | _, _, .cons e _ (.nil _), _ => e
  | _, _, .cons _ _ (.cons e' hs' p'), _ => Path.lastEdge (.cons e' hs' p') (Nat.succ_pos _)

theorem Path.lastEdge_mem_edges {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} (p : G.Path x y) (hp : 0 < p.length) :
    p.lastEdge hp ∈ p.edges := by
  induction p with
  | nil _ => exact absurd hp (lt_irrefl 0)
  | cons e hs q ih =>
    cases q with
    | nil _ => simp [Path.lastEdge]
    | cons e' hs' q' =>
      have hmem := ih (Nat.succ_pos _)
      exact List.mem_cons_of_mem e hmem

theorem Path.tgt_lastEdge {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} (p : G.Path x y) (hp : 0 < p.length) :
    G.tgt (p.lastEdge hp) = y := by
  induction p with
  | nil _ => exact absurd hp (lt_irrefl 0)
  | cons e hs q ih =>
    cases q with
    | nil _ => rfl
    | cons e' hs' q' => exact ih (Nat.succ_pos _)

/-- Appending a single edge `e` makes `e` the last edge of the resulting path. -/
theorem Path.lastEdge_append_single {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {x y : G.V} (p : G.Path x y) (e : G.E) (he : G.src e = y) :
    (p.append (.cons e he (.nil _))).lastEdge (by simp) = e := by
  induction p with
  | nil _ => rfl
  | cons e' hs' p' ih =>
    cases p' with
    | nil _ => rfl
    | cons e'' hs'' p'' => exact ih he

/-- Reachability relation in `G`. -/
def Reachable {C : Type v} (G : LabeledGraph.{u, w_u, v} C) (x y : G.V) : Prop :=
  Nonempty (G.Path x y)

theorem Reachable.refl {C : Type v} (G : LabeledGraph.{u, w_u, v} C) (x : G.V) :
    G.Reachable x x := ⟨.nil x⟩

theorem Reachable.trans {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {x y z : G.V}
    (h₁ : G.Reachable x y) (h₂ : G.Reachable y z) : G.Reachable x z :=
  let ⟨p⟩ := h₁; let ⟨q⟩ := h₂; ⟨p.append q⟩

theorem Reachable.of_edge {C : Type v} {G : LabeledGraph.{u, w_u, v} C} (e : G.E) :
    G.Reachable (G.src e) (G.tgt e) := ⟨.cons e rfl (.nil _)⟩

/-- An infinite directed path in `G`. -/
structure InfinitePath {C : Type v} (G : LabeledGraph.{u, w_u, v} C) where
  v : ℕ → G.V
  e : ℕ → G.E
  hsrc : ∀ n, G.src (e n) = v n
  htgt : ∀ n, G.tgt (e n) = v (n + 1)

/-- A graph satisfies `W_∃` if every infinite path has its label word in `W_∃`. -/
def SatisfiesWExists {C : Type v} (G : LabeledGraph.{u, w_u, v} C) (w : ℕ → C → ℤ) : Prop :=
  ∀ p : G.InfinitePath, WExists w (fun n => G.lbl (p.e n))

/-- Induced subgraph on a vertex predicate `P`. -/
def inducedSubgraph {C : Type v} (G : LabeledGraph.{u, w_u, v} C) (P : G.V → Prop) :
    LabeledGraph.{u, w_u, v} C where
  V := {x : G.V // P x}
  E := {e : G.E // P (G.src e) ∧ P (G.tgt e)}
  src e := ⟨G.src e.val, e.property.1⟩
  tgt e := ⟨G.tgt e.val, e.property.2⟩
  lbl e := G.lbl e.val

/-- Reachable cone `G[v]`. -/
def cone {C : Type v} (G : LabeledGraph.{u, w_u, v} C) (v : G.V) :
    LabeledGraph.{u, w_u, v} C :=
  G.inducedSubgraph (G.Reachable v)

/-- Lift a path in an induced subgraph `G.inducedSubgraph P` back into `G`. -/
def Path.ofInduced {C : Type v} {G : LabeledGraph.{u, w_u, v} C} {P : G.V → Prop} :
    ∀ {x y : (G.inducedSubgraph P).V},
      (G.inducedSubgraph P).Path x y → G.Path x.val y.val
  | _, _, .nil x => .nil x.val
  | _, _, .cons e hs p => .cons e.val (congrArg Subtype.val hs) p.ofInduced

theorem Reachable.of_induced {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {P : G.V → Prop} {x y : (G.inducedSubgraph P).V}
    (h : (G.inducedSubgraph P).Reachable x y) : G.Reachable x.val y.val :=
  let ⟨p⟩ := h; ⟨p.ofInduced⟩

/-- If `¬ P` is forward-closed, any path in `G` ending in `P` stays inside `P`. -/
def Path.toInducedOfComplClosed {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {P : G.V → Prop}
    (hcompl : ∀ e : G.E, ¬ P (G.src e) → ¬ P (G.tgt e)) :
    ∀ {x y : G.V}, G.Path x y → (hy : P y) →
      Σ' (hx : P x), (G.inducedSubgraph P).Path ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil _, hy => ⟨hy, .nil _⟩
  | _, _, .cons e hs p, hy =>
    let ⟨hmid, p'⟩ := p.toInducedOfComplClosed hcompl hy
    have hsrc : P (G.src e) := by
      by_contra hnot
      exact hcompl e hnot hmid
    ⟨hs ▸ hsrc, .cons ⟨e, hsrc, hmid⟩ (Subtype.ext hs) p'⟩

/-- If `P` is forward-closed, any path in `G` starting in `P` stays inside `P`. -/
def Path.toInducedOfClosed {C : Type v} {G : LabeledGraph.{u, w_u, v} C}
    {P : G.V → Prop}
    (hclosed : ∀ e : G.E, P (G.src e) → P (G.tgt e)) :
    ∀ {x y : G.V}, G.Path x y → (hx : P x) →
      Σ' (hy : P y), (G.inducedSubgraph P).Path ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil _, hx => ⟨hx, .nil _⟩
  | _, _, .cons e hs p, hx =>
    have hsrc : P (G.src e) := hs.symm ▸ hx
    have htgt : P (G.tgt e) := hclosed e hsrc
    let ⟨hy, p'⟩ := p.toInducedOfClosed hclosed htgt
    ⟨hy, .cons ⟨e, hsrc, htgt⟩ (Subtype.ext hs) p'⟩

end LabeledGraph

/-! ### Marked graphs and tight threshold subgraphs -/

/-- A `k`-marked graph equips every edge with a marker subset `mark e : Fin k → Prop`. -/
structure MarkedGraph (C : Type v) (k : ℕ) extends LabeledGraph.{u, w_u, v} C where
  mark : E → Fin k → Prop

/-- A labelled graph viewed as a `0`-marked graph. -/
def LabeledGraph.withZeroMarks {C : Type v} (G : LabeledGraph.{u, w_u, v} C) :
    MarkedGraph.{u, w_u, v} C 0 where
  toLabeledGraph := G
  mark _ r := Fin.elim0 r

namespace MarkedGraph

/-- Induced `k`-marked subgraph on a vertex predicate `P`, preserving edge markers verbatim. -/
def inducedSubgraph {C : Type v} {k : ℕ} (G : MarkedGraph.{u, w_u, v} C k) (P : G.V → Prop) :
    MarkedGraph.{u, w_u, v} C k where
  toLabeledGraph := G.toLabeledGraph.inducedSubgraph P
  mark e := G.mark e.val

/-- Reachable cone `G[v]` as a `k`-marked subgraph. -/
def cone {C : Type v} {k : ℕ} (G : MarkedGraph.{u, w_u, v} C k) (v : G.V) :
    MarkedGraph.{u, w_u, v} C k :=
  G.inducedSubgraph (G.toLabeledGraph.Reachable v)

end MarkedGraph

/-- The `(k + 1)`-marked tight threshold subgraph `H_q` for threshold `q : ℕ`. -/
def tightThresholdGraph {C : Type v} (w : ℕ → C → ℤ) {k : ℕ}
    (G : MarkedGraph.{u, w_u, v} C k) (i : ℕ) (h : G.V → ℕ) (q : ℕ) :
    MarkedGraph.{u, w_u, v} C (k + 1) where
  V := {v : G.V // q ≤ h v}
  E := {e : G.E //
    q ≤ h (G.src e) ∧ q ≤ h (G.tgt e) ∧
      (h (G.src e) : ℤ) + w i (G.lbl e) = (h (G.tgt e) : ℤ)}
  src e := ⟨G.src e.val, e.property.1⟩
  tgt e := ⟨G.tgt e.val, e.property.2.1⟩
  lbl e := G.lbl e.val
  mark e r :=
    if hr : r.val < k then G.mark e.val ⟨r.val, hr⟩
    else h (G.tgt e.val) = q

/-! ### Abstract marked-map families and persistent bad cores -/

/-- Operations on marked-graph maps sufficient to remove all mappable cones and run
the fair diagonalization argument. -/
structure MarkedMaps (C : Type v) where
  Maps : {k : ℕ} → MarkedGraph.{u, w_u, v} C k → Prop
  ofHom : ∀ {k} {G₁ G₂ : MarkedGraph.{u, w_u, v} C k}
    (fV : G₁.V → G₂.V) (fE : G₁.E → G₂.E),
    (∀ e, G₂.src (fE e) = fV (G₁.src e)) → (∀ e, G₂.tgt (fE e) = fV (G₁.tgt e)) →
    (∀ e, G₂.lbl (fE e) = G₁.lbl e) → (∀ e, G₂.mark (fE e) = G₁.mark e) →
    Maps G₂ → Maps G₁
  goodPart : ∀ {k} (G : MarkedGraph.{u, w_u, v} C k),
    Maps (G.inducedSubgraph (fun v => Maps (G.cone v)))
  twoParts : ∀ {k} (G : MarkedGraph.{u, w_u, v} C k) (P : G.V → Prop),
    (∀ e, P (G.src e) → P (G.tgt e)) →
    Maps (G.inducedSubgraph (fun v => ¬ P v)) → Maps (G.inducedSubgraph P) → Maps G
  emptyEdges : ∀ {k} (G : MarkedGraph.{u, w_u, v} C k), (∀ _ : G.E, False) → Maps G
  missing : ∀ {k} (G : MarkedGraph.{u, w_u, v} C (k + 1)) (r : Fin (k + 1)),
    (∀ e, ¬ G.mark e r) → Maps G

namespace MarkedMaps

/-- `G.cone u` embeds into `G.cone v` whenever `u` is reachable from `v`. -/
theorem cone_of_reachable {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    {G : MarkedGraph.{u, w_u, v} C k} {v u : G.V}
    (hvu : G.toLabeledGraph.Reachable v u) (hv : F.Maps (G.cone v)) :
    F.Maps (G.cone u) :=
  F.ofHom (G₁ := G.cone u) (G₂ := G.cone v)
    (fun x => ⟨x.val, hvu.trans x.property⟩)
    (fun e => ⟨e.val, hvu.trans e.property.1, hvu.trans e.property.2⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hv

/-- A cone inside a cone `(G.cone v).cone u` is isomorphic to `G.cone u.val`. -/
theorem cone_cone_iff {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    {G : MarkedGraph.{u, w_u, v} C k} (v : G.V) (u : (G.cone v).V) :
    F.Maps ((G.cone v).cone u) ↔ F.Maps (G.cone u.val) := by
  constructor
  · intro h
    refine F.ofHom (G₂ := (G.cone v).cone u)
      (fun x => ⟨⟨x.val, u.property.trans x.property⟩, ?_⟩)
      (fun e => ⟨⟨e.val, u.property.trans e.property.1, u.property.trans e.property.2⟩, ?_, ?_⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h
    · obtain ⟨p⟩ := x.property
      have hcl : ∀ e : G.E, G.toLabeledGraph.Reachable v (G.src e) →
          G.toLabeledGraph.Reachable v (G.tgt e) :=
        fun e hs => hs.trans (LabeledGraph.Reachable.of_edge e)
      exact ⟨(p.toInducedOfClosed hcl u.property).2⟩
    · obtain ⟨p⟩ := e.property.1
      have hcl : ∀ e' : G.E, G.toLabeledGraph.Reachable v (G.src e') →
          G.toLabeledGraph.Reachable v (G.tgt e') :=
        fun e' hs => hs.trans (LabeledGraph.Reachable.of_edge e')
      exact ⟨(p.toInducedOfClosed hcl u.property).2⟩
    · obtain ⟨p⟩ := e.property.2
      have hcl : ∀ e' : G.E, G.toLabeledGraph.Reachable v (G.src e') →
          G.toLabeledGraph.Reachable v (G.tgt e') :=
        fun e' hs => hs.trans (LabeledGraph.Reachable.of_edge e')
      exact ⟨(p.toInducedOfClosed hcl u.property).2⟩
  · intro h
    exact F.ofHom (G₁ := (G.cone v).cone u) (G₂ := G.cone u.val)
      (fun x => ⟨x.val.val, LabeledGraph.Reachable.of_induced x.property⟩)
      (fun e => ⟨e.val.val, LabeledGraph.Reachable.of_induced e.property.1,
        LabeledGraph.Reachable.of_induced e.property.2⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h

/-- The good part of a `k`-marked graph: vertices whose reachable cone is mappable. -/
def Good {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    (G : MarkedGraph.{u, w_u, v} C k) (v : G.V) : Prop :=
  F.Maps (G.cone v)

theorem good_closed {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    (G : MarkedGraph.{u, w_u, v} C k) (e : G.E) (hs : F.Good G (G.src e)) :
    F.Good G (G.tgt e) :=
  F.cone_of_reachable (LabeledGraph.Reachable.of_edge e) hs

/-- The bad core `B = G[V \ F.Good G]`. -/
def BadCore {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ} (G : MarkedGraph.{u, w_u, v} C k) :
    MarkedGraph.{u, w_u, v} C k :=
  G.inducedSubgraph (fun v => ¬ F.Good G v)

/-- If `G` is unmappable, `F.BadCore G` is nonempty. -/
theorem core_nonempty {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    {G : MarkedGraph.{u, w_u, v} C k} (hbad : ¬ F.Maps G) :
    Nonempty (F.BadCore G).V := by
  by_contra hemp
  have hall : ∀ v : G.V, F.Good G v := by
    intro v
    by_contra hnot
    exact hemp ⟨⟨v, hnot⟩⟩
  have hm := F.goodPart G
  exact hbad (F.ofHom (G₁ := G) (G₂ := G.inducedSubgraph (F.Good G))
    (fun v => ⟨v, hall v⟩)
    (fun e => ⟨e, hall (G.src e), hall (G.tgt e)⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm)

/-- Persistence: every reachable cone in `F.BadCore G` is unmappable. -/
theorem core_bad {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    {G : MarkedGraph.{u, w_u, v} C k} (v : (F.BadCore G).V) :
    ¬ F.Maps ((F.BadCore G).cone v) := by
  intro hmB
  let Cv := G.cone v.val
  let P : Cv.V → Prop := fun x => F.Good G x.val
  have hP_closed : ∀ e : Cv.E, P (Cv.src e) → P (Cv.tgt e) :=
    fun e hs => F.good_closed G e.val hs
  have hL : F.Maps (Cv.inducedSubgraph P) :=
    F.ofHom (G₁ := Cv.inducedSubgraph P) (G₂ := G.inducedSubgraph (F.Good G))
      (fun x => ⟨x.val.val, x.property⟩)
      (fun e => ⟨e.val.val, e.property.1, e.property.2⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (F.goodPart G)
  have hH : F.Maps (Cv.inducedSubgraph (fun x => ¬ P x)) := by
    have hcompl : ∀ e : G.E, ¬ (¬ F.Good G (G.src e)) → ¬ (¬ F.Good G (G.tgt e)) :=
      fun e hs => not_not.mpr (F.good_closed G e (not_not.mp hs))
    refine F.ofHom (G₂ := (F.BadCore G).cone v)
      (fun x => ⟨⟨x.val.val, x.property⟩, ?_⟩)
      (fun e => ⟨⟨e.val.val, e.property.1, e.property.2⟩, ?_, ?_⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hmB
    · obtain ⟨p⟩ := x.val.property
      have hres := p.toInducedOfComplClosed (P := fun y => ¬ F.Good G y) hcompl x.property
      exact ⟨hres.2⟩
    · obtain ⟨p⟩ := e.val.property.1
      have hres := p.toInducedOfComplClosed (P := fun y => ¬ F.Good G y) hcompl e.property.1
      exact ⟨hres.2⟩
    · obtain ⟨p⟩ := e.val.property.2
      have hres := p.toInducedOfComplClosed (P := fun y => ¬ F.Good G y) hcompl e.property.2
      exact ⟨hres.2⟩
  have hCv : F.Maps Cv := F.twoParts Cv P hP_closed hH hL
  exact v.property hCv

/-- Any graph whose cones are all unmappable has no sinks. -/
theorem no_sinks_of_all_cones_bad {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    {B : MarkedGraph.{u, w_u, v} C k}
    (hbad : ∀ v : B.V, ¬ F.Maps (B.cone v)) (v : B.V) :
    ∃ e : B.E, B.src e = v := by
  by_contra hnone
  push Not at hnone
  have hno_edge : ∀ e : (B.cone v).E, False := by
    intro e
    have hreach_eq : ∀ u, B.toLabeledGraph.Reachable v u → u = v := by
      intro u ⟨p⟩
      cases p with
      | nil _ => rfl
      | cons e₀ hs₀ _ => exact absurd hs₀ (hnone e₀)
    have hs := hreach_eq (B.src e.val) e.property.1
    exact hnone e.val hs
  apply hbad v
  exact F.emptyEdges _ hno_edge

/-- In a graph whose cones are all unmappable, every marker `r : Fin (k + 1)`
is reachable from every vertex by a positive-length path whose last edge carries `r`. -/
theorem marker_reachable_of_all_cones_bad {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    {B : MarkedGraph.{u, w_u, v} C (k + 1)}
    (hbad : ∀ v : B.V, ¬ F.Maps (B.cone v))
    (v : B.V) (r : Fin (k + 1)) :
    ∃ (u : B.V) (p : B.toLabeledGraph.Path v u) (hp : 0 < p.length),
      B.mark (p.lastEdge hp) r := by
  by_contra hnone
  push Not at hnone
  have hno_mark : ∀ e : (B.cone v).E, ¬ B.mark e.val r := by
    intro e hm
    obtain ⟨p⟩ := e.property.1
    let q : B.toLabeledGraph.Path v (B.tgt e.val) := p.append (.cons e.val rfl (.nil _))
    have hq_pos : 0 < q.length := by simp [q]
    have hlast : q.lastEdge hq_pos = e.val :=
      LabeledGraph.Path.lastEdge_append_single p e.val rfl
    exact hnone (B.tgt e.val) q hq_pos (hlast.symm ▸ hm)
  exact hbad v (F.missing _ r hno_mark)

/-- From any vertex `v` in a graph `B` whose cones are all unmappable, there is a
positive-length path visiting every marker `r : Fin k` on at least one of its edges. -/
theorem marker_round {C : Type v} (F : MarkedMaps.{u, w_u, v} C) {k : ℕ}
    {B : MarkedGraph.{u, w_u, v} C k}
    (hbad : ∀ v : B.V, ¬ F.Maps (B.cone v)) (v : B.V) :
    ∃ (u : B.V) (p : B.toLabeledGraph.Path v u),
      0 < p.length ∧ ∀ r : Fin k, ∃ e ∈ p.edges, B.mark e r := by
  obtain ⟨e₀, he₀⟩ := F.no_sinks_of_all_cones_bad hbad v
  let p₀ : B.toLabeledGraph.Path v (B.tgt e₀) := .cons e₀ he₀ (.nil _)
  cases k with
  | zero =>
    exact ⟨B.tgt e₀, p₀, by simp [p₀], fun r => Fin.elim0 r⟩
  | succ k' =>
    have hrec : ∀ m ≤ k' + 1,
        ∃ (u : B.V) (p : B.toLabeledGraph.Path v u),
          0 < p.length ∧ ∀ r : Fin (k' + 1), r.val < m → ∃ e ∈ p.edges, B.mark e r := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨B.tgt e₀, p₀, by simp [p₀], fun r hr => absurd hr (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨u₁, p₁, hp₁_pos, hp₁_cov⟩ := ih (Nat.le_of_succ_le hm)
        let rm : Fin (k' + 1) := ⟨m, hm⟩
        obtain ⟨u₂, p₂, hp₂_pos, hp₂_mark⟩ := F.marker_reachable_of_all_cones_bad hbad u₁ rm
        refine ⟨u₂, p₁.append p₂, by simp; omega, fun r hr => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · obtain ⟨e, he_mem, he_mark⟩ := hp₁_cov r hlt
          exact ⟨e, by simp [he_mem], he_mark⟩
        · have hr_eq : r = rm := Fin.ext heq
          rw [hr_eq]
          exact ⟨p₂.lastEdge hp₂_pos, by simp [p₂.lastEdge_mem_edges hp₂_pos], hp₂_mark⟩
    obtain ⟨u, p, hp_pos, hp_cov⟩ := hrec (k' + 1) le_rfl
    exact ⟨u, p, hp_pos, fun r => hp_cov r r.isLt⟩

end MarkedMaps

end PositionalUnions
