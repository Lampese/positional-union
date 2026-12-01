module

public import PositionalUnions.Graphs
public import Mathlib.Data.Fintype.Basic

/-!
# Game Arenas, Minimum-History Strategy Compression, and Adam's Memory Bound

This module formalizes:
* `Arena C`: set-sized two-player game arena with Eve/Adam vertex partition and no sinks.
* `History`, `Strategy`, `PositionalStrategy`, `PlayConsistent`, `WinsFrom`,
  `UniformlyPositionalOn`, and `PrefixIndependent`.
* Lemma A.1 (`min_history_strategy_compression`): uniform positionality from
  well-ordered, target-down monotone, sound graph-universal targets for any
  prefix-independent objective `W`.
* Finite disjunctions `WExistsFin`.
* Proposition 6.1 (`adam_infinite_memory_lower_bound`): Adam's infinite-memory
  lower bound on a one-vertex arena with two coordinates.
-/

@[expose] public section

universe u w_u v

namespace PositionalUnions

/-! ### Arenas, histories, strategies, and uniform positionality -/

/-- A two-player game arena over edge labels `C`: a labelled directed multigraph with
Eve's vertices `isEve` (Adam owns `¬ isEve`) and no sinks. -/
structure Arena (C : Type v) extends LabeledGraph.{u, w_u, v} C where
  isEve : V → Prop
  no_sink : ∀ v : V, ∃ e : E, src e = v

/-- Finite play history in `A` from initial vertex `v₀` to current vertex `v`. -/
inductive History {C : Type v} (A : Arena.{u, w_u, v} C) (v₀ : A.V) : A.V → Type (max u w_u)
  | start : History A v₀ v₀
  | snoc {v : A.V} (h : History A v₀ v) (e : A.E) (hs : A.src e = v) : History A v₀ (A.tgt e)

namespace History

/-- Edge labels read along a finite history `h`, from oldest to newest. -/
def labels {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ : A.V} :
    ∀ {v : A.V}, History A v₀ v → List C
  | _, .start => []
  | _, .snoc h e _ => h.labels ++ [A.lbl e]

/-- Concatenate `h₁ : History A v₀ x` with `h₂ : History A x y`. -/
def append {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ x : A.V} (h₁ : History A v₀ x) :
    ∀ {y : A.V}, History A x y → History A v₀ y
  | _, .start => h₁
  | _, .snoc h₂ e hs => .snoc (h₁.append h₂) e hs

/-- Prepend a single edge `e` (from `v₀` to `A.tgt e`) to a history starting at `A.tgt e`. -/
def consEdge {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ : A.V}
    (e : A.E) (hs : A.src e = v₀) : ∀ {y : A.V}, History A (A.tgt e) y → History A v₀ y
  | _, .start => .snoc .start e hs
  | _, .snoc h e' hs' => .snoc (consEdge e hs h) e' hs'

theorem append_consEdge {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ x : A.V}
    (h₁ : History A v₀ x) (e : A.E) (hs : A.src e = x) :
    ∀ {y : A.V} (h₂ : History A (A.tgt e) y),
      h₁.append (consEdge e hs h₂) = (History.snoc h₁ e hs).append h₂
  | _, .start => rfl
  | _, .snoc h₂ e' hs' => congrArg (fun h => History.snoc h e' hs') (append_consEdge h₁ e hs h₂)

end History

/-- Extract the finite history of length `n` along an infinite play `π` in `A`. -/
def playHistory {C : Type v} {A : Arena.{u, w_u, v} C}
    (π : A.toLabeledGraph.InfinitePath) : ∀ n : ℕ, History A (π.v 0) (π.v n)
  | 0 => .start
  | n + 1 => (π.htgt n) ▸ History.snoc (playHistory π n) (π.e n) (π.hsrc n)

/-- Prepend a single edge `e` to an infinite path `π` starting at `A.tgt e`. -/
@[reducible] def consInfinitePath {C : Type v} {A : Arena.{u, w_u, v} C}
    (e : A.E) (π : A.toLabeledGraph.InfinitePath) (h0 : π.v 0 = A.tgt e) :
    A.toLabeledGraph.InfinitePath where
  v
    | 0 => A.src e
    | n + 1 => π.v n
  e
    | 0 => e
    | n + 1 => π.e n
  hsrc
    | 0 => rfl
    | n + 1 => π.hsrc n
  htgt
    | 0 => h0.symm
    | n + 1 => π.htgt n

/-- Cast a history's startpoint along an equality `h : v₀ = v₁`. -/
def History.castStart {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ v₁ x : A.V}
    (heq : v₀ = v₁) (h : History A v₀ x) : History A v₁ x :=
  heq ▸ h

theorem History.start_append {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ : A.V} :
    ∀ {x : A.V} (h : History A v₀ x), History.append History.start h = h
  | _, .start => rfl
  | _, .snoc h e hs => congrArg (fun z => History.snoc z e hs) (History.start_append h)

theorem History.consEdge_castStart_start {C : Type v} {A : Arena.{u, w_u, v} C}
    {v₀ x : A.V} (e : A.E) (hs : A.src e = v₀) (h0 : x = A.tgt e) :
    h0.symm ▸ History.snoc History.start e hs =
      History.consEdge e hs (History.castStart h0 History.start) := by
  cases h0; rfl

theorem History.consEdge_castEnd {C : Type v} {A : Arena.{u, w_u, v} C}
    {v₀ x y : A.V} (e : A.E) (hs : A.src e = v₀) (heq : x = y) (h : History A (A.tgt e) x) :
    History.consEdge e hs (heq ▸ h) = heq ▸ History.consEdge e hs h := by
  cases heq; rfl

theorem History.castStart_castEnd {C : Type v} {A : Arena.{u, w_u, v} C}
    {v₀ v₁ x y : A.V} (hs : v₀ = v₁) (he : x = y) (h : History A v₀ x) :
    History.castStart hs (he ▸ h) = he ▸ History.castStart hs h := by
  cases hs; cases he; rfl

theorem History.castStart_snoc {C : Type v} {A : Arena.{u, w_u, v} C}
    {v₀ v₁ x : A.V} (h0 : v₀ = v₁) (h : History A v₀ x) (e : A.E) (hs : A.src e = x) :
    History.castStart h0 (History.snoc h e hs) = History.snoc (History.castStart h0 h) e hs := by
  cases h0; rfl

theorem History.append_castEnd {C : Type v} {A : Arena.{u, w_u, v} C}
    {v₀ x y z : A.V} (h₁ : History A v₀ x) (heq : y = z) (h₂ : History A x y) :
    h₁.append (heq ▸ h₂) = heq ▸ (h₁.append h₂) := by
  cases heq; rfl

theorem playHistory_consInfinitePath {C : Type v} {A : Arena.{u, w_u, v} C}
    (e : A.E) (π : A.toLabeledGraph.InfinitePath) (h0 : π.v 0 = A.tgt e) (n : ℕ) :
    playHistory (consInfinitePath e π h0) (n + 1) =
      History.consEdge e rfl (History.castStart h0 (playHistory π n)) := by
  induction n with
  | zero => exact History.consEdge_castStart_start e rfl h0
  | succ n ih =>
    change (π.htgt n) ▸ History.snoc (playHistory (consInfinitePath e π h0) (n + 1))
        (π.e n) (π.hsrc n) =
      History.consEdge e rfl (History.castStart h0 ((π.htgt n) ▸
        History.snoc (playHistory π n) (π.e n) (π.hsrc n)))
    rw [ih, History.castStart_castEnd, History.consEdge_castEnd, History.castStart_snoc]
    rfl

/-- A general (history-dependent) strategy for Eve in arena `A`. -/
structure Strategy {C : Type v} (A : Arena.{u, w_u, v} C) : Type (max u w_u) where
  move : ∀ {v₀ v : A.V}, History A v₀ v → A.isEve v → {e : A.E // A.src e = v}

/-- A positional (memoryless) strategy for Eve in arena `A`. -/
def PositionalStrategy {C : Type v} (A : Arena.{u, w_u, v} C) : Type (max u w_u) :=
  ∀ v : A.V, A.isEve v → {e : A.E // A.src e = v}

/-- Coerce a positional strategy to a general strategy. -/
def PositionalStrategy.toStrategy {C : Type v} {A : Arena.{u, w_u, v} C}
    (τ : PositionalStrategy A) : Strategy A :=
  ⟨fun {_ _} _ heve => τ _ heve⟩

/-- Consistency of a finite history with a general strategy `σ`. -/
def ConsistentHistory {C : Type v} (A : Arena.{u, w_u, v} C) (σ : Strategy A) {v₀ : A.V} :
    ∀ {v : A.V}, History A v₀ v → Prop
  | _, .start => True
  | _, @History.snoc _ _ _ v h e _ =>
      ConsistentHistory A σ h ∧ ∀ heve : A.isEve v, e = (σ.move h heve).val

theorem consistentHistory_start {C : Type v} {A : Arena.{u, w_u, v} C}
    {σ : Strategy A} {v₀ : A.V} :
    ConsistentHistory A σ (.start : History A v₀ v₀) :=
  trivial

theorem consistentHistory_snoc_iff {C : Type v} {A : Arena.{u, w_u, v} C}
    {σ : Strategy A} {v₀ v : A.V} {h : History A v₀ v} {e : A.E} {hs : A.src e = v} :
    ConsistentHistory A σ (History.snoc h e hs) ↔
      ConsistentHistory A σ h ∧ ∀ heve : A.isEve v, e = (σ.move h heve).val :=
  Iff.rfl

/-- Consistency of an infinite play `π` with a general strategy `σ`. -/
def PlayConsistent {C : Type v} (A : Arena.{u, w_u, v} C) (σ : Strategy A)
    (π : A.toLabeledGraph.InfinitePath) : Prop :=
  ∀ (n : ℕ) (heve : A.isEve (π.v n)), π.e n = (σ.move (playHistory π n) heve).val

/-- Consistency of an infinite play `π` with a positional strategy `τ`. -/
def PositionalConsistent {C : Type v} (A : Arena.{u, w_u, v} C) (τ : PositionalStrategy A)
    (π : A.toLabeledGraph.InfinitePath) : Prop :=
  ∀ (n : ℕ) (heve : A.isEve (π.v n)), π.e n = (τ (π.v n) heve).val

theorem playConsistent_toStrategy_iff {C : Type v} {A : Arena.{u, w_u, v} C}
    (τ : PositionalStrategy A) (π : A.toLabeledGraph.InfinitePath) :
    PlayConsistent A τ.toStrategy π ↔ PositionalConsistent A τ π :=
  Iff.rfl

/-- Eve wins from `v₀` with strategy `σ` for objective `W : (ℕ → C) → Prop`. -/
def StrategyWinsFrom {C : Type v} (A : Arena.{u, w_u, v} C) (W : (ℕ → C) → Prop)
    (σ : Strategy A) (v₀ : A.V) : Prop :=
  ∀ π : A.toLabeledGraph.InfinitePath,
    π.v 0 = v₀ → PlayConsistent A σ π → W (fun n => A.lbl (π.e n))

/-- `v₀` belongs to Eve's winning region `V_win` for objective `W`. -/
@[reducible] def WinsFrom {C : Type v} (A : Arena.{u, w_u, v} C) (W : (ℕ → C) → Prop)
    (v₀ : A.V) : Prop :=
  ∃ σ : Strategy A, StrategyWinsFrom A W σ v₀

/-- Objective `W` is uniformly positional on arena `A`: there is a single positional strategy `τ`
winning from every vertex in Eve's winning region. -/
def UniformlyPositionalOn {C : Type v} (A : Arena.{u, w_u, v} C) (W : (ℕ → C) → Prop) : Prop :=
  ∃ τ : PositionalStrategy A,
    ∀ v₀ : A.V, WinsFrom A W v₀ → StrategyWinsFrom A W τ.toStrategy v₀

/-- Prefix independence of an ω-word objective `W : (ℕ → C) → Prop`. -/
def PrefixIndependent {C : Type v} (W : (ℕ → C) → Prop) : Prop :=
  ∀ (u : List C) (a : ℕ → C), W (prependWord u a) ↔ W a

/-! ### Prepending a finite history to an infinite play -/

section PrependHistory

/-- Prepend a finite history `h : History A v₀ x` onto an infinite play `π` starting at `x`. -/
def prependHistory {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ : A.V} :
    ∀ {x : A.V}, History A v₀ x →
      (π : A.toLabeledGraph.InfinitePath) → π.v 0 = x → A.toLabeledGraph.InfinitePath
  | _, .start, π, _ => π
  | _, .snoc h e hs, π, hx =>
      prependHistory h (consInfinitePath e π hx) hs

theorem prependHistory_v0 {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ : A.V} :
    ∀ {x : A.V} (h : History A v₀ x) (π : A.toLabeledGraph.InfinitePath) (hx : π.v 0 = x),
      (prependHistory h π hx).v 0 = v₀
  | _, .start, _, hx => hx
  | _, .snoc h e hs, π, hx => prependHistory_v0 h (consInfinitePath e π hx) hs

theorem prependWord_append {C : Type v} (u v : List C) (a : ℕ → C) :
    prependWord (u ++ v) a = prependWord u (prependWord v a) := by
  funext n
  unfold prependWord
  by_cases h1 : n < u.length
  · have h2 : n < (u ++ v).length := by simp; omega
    simp only [h1, h2, ↓reduceDIte]
    exact List.getElem_append_left h1
  · by_cases h2 : n < (u ++ v).length
    · have h3 : n - u.length < v.length := by simp at h2; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact List.getElem_append_right (by omega)
    · have h3 : ¬ n - u.length < v.length := by simp at h2; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hsub : n - (u ++ v).length = n - u.length - v.length := by simp; omega
      rw [hsub]

theorem prependHistory_labels {C : Type v} {A : Arena.{u, w_u, v} C} {v₀ : A.V} :
    ∀ {x : A.V} (h : History A v₀ x) (π : A.toLabeledGraph.InfinitePath) (hx : π.v 0 = x),
      (fun n => A.lbl ((prependHistory h π hx).e n)) =
        prependWord h.labels (fun n => A.lbl (π.e n))
  | _, .start, π, _ => by
    funext n; simp [prependHistory, History.labels, prependWord]
  | _, .snoc h e hs, π, hx => by
    rw [prependHistory, prependHistory_labels h (consInfinitePath e π hx) hs]
    rw [History.labels, prependWord_append]
    congr 1
    funext n
    cases n with
    | zero => simp [prependWord]
    | succ n => simp [prependWord]

theorem prependHistory_consistent {C : Type v} {A : Arena.{u, w_u, v} C}
    {σ : Strategy A} {v₀ : A.V} :
    ∀ {x : A.V} (h : History A v₀ x) (π : A.toLabeledGraph.InfinitePath) (hx : π.v 0 = x),
      ConsistentHistory A σ h →
      (∀ (n : ℕ) (heve : A.isEve (π.v n)),
        π.e n = (σ.move (h.append (History.castStart hx (playHistory π n))) heve).val) →
      PlayConsistent A σ (prependHistory h π hx)
  | _, .start, π, hx, _, htail => by
    intro n heve
    have h1 := htail n heve
    rw [History.start_append] at h1
    have hcast : ∀ {w₀ w₁ y : A.V} (eq : w₀ = w₁) (hh : History A w₀ y) (he : A.isEve y),
        (σ.move (History.castStart eq hh) he).val = (σ.move hh he).val := by
      intro w₀ w₁ y eq hh he; cases eq; rfl
    rwa [hcast hx (playHistory π n) heve] at h1
  | _, .snoc h e hs, π, hx, hcon_snoc, htail => by
    obtain ⟨hcon, hedge⟩ := consistentHistory_snoc_iff.mp hcon_snoc
    apply prependHistory_consistent h (consInfinitePath e π hx) hs hcon
    intro n heve
    cases n with
    | zero =>
      change e = (σ.move (h.append (History.castStart hs History.start)) heve).val
      have hcast0 : ∀ {w₀ w₁ : A.V} (eq : w₀ = w₁) (hh : History A v₀ w₁) (he : A.isEve w₀),
          (σ.move (hh.append (History.castStart eq History.start)) he).val =
            (σ.move hh (eq ▸ he)).val := by
        intro w₀ w₁ eq hh he; cases eq; rfl
      rw [hcast0 hs h heve]
      exact hedge (hs ▸ heve)
    | succ n =>
      have hph : playHistory (consInfinitePath e π hx) (n + 1) =
          History.consEdge e rfl (History.castStart hx (playHistory π n)) :=
        playHistory_consInfinitePath e π hx n
      have hcast_cons : ∀ {w₀ w₁ y : A.V} (e' : A.E) (hs' : A.src e' = w₀) (eq : w₀ = w₁)
          (hh : History A (A.tgt e') y),
          History.castStart eq (History.consEdge e' hs' hh) =
            History.consEdge e' (hs'.trans eq) hh := by
        intro w₀ w₁ y e' hs' eq hh; cases eq; rfl
      change π.e n =
        (σ.move (h.append (History.castStart hs (playHistory (consInfinitePath e π hx) (n + 1))))
          heve).val
      rw [hph, hcast_cons e rfl hs (History.castStart hx (playHistory π n)),
          History.append_consEdge]
      exact htail n heve

/-- Continuation lemma: if `h : History A v₀ x` is consistent with a winning strategy `σ`
from `v₀` for a prefix-independent objective `W`, then `x ∈ V_win`. -/
theorem winsFrom_of_consistentHistory {C : Type v} {A : Arena.{u, w_u, v} C}
    {W : (ℕ → C) → Prop} (hpref : PrefixIndependent W)
    {σ : Strategy A} {v₀ x : A.V}
    (hwin : StrategyWinsFrom A W σ v₀)
    (h : History A v₀ x) (hcon : ConsistentHistory A σ h) :
    WinsFrom A W x := by
  classical
  let σ' : Strategy A := ⟨fun {w₀ w} h' heve =>
    if hw : w₀ = x then
      σ.move (h.append (History.castStart hw h')) heve
    else
      let e_any := Classical.choose (A.no_sink w)
      ⟨e_any, Classical.choose_spec (A.no_sink w)⟩⟩
  refine ⟨σ', fun π hx hπ_con => ?_⟩
  have htail : ∀ (n : ℕ) (heve : A.isEve (π.v n)),
      π.e n = (σ.move (h.append (History.castStart hx (playHistory π n))) heve).val := by
    intro n heve
    have hstep := hπ_con n heve
    dsimp only [σ'] at hstep
    simp only [hx, ↓reduceDIte] at hstep
    exact hstep
  have hfull_con := prependHistory_consistent h π hx hcon htail
  have hfull_v0 := prependHistory_v0 h π hx
  have hfull_win := hwin (prependHistory h π hx) hfull_v0 hfull_con
  rw [prependHistory_labels h π hx] at hfull_win
  exact (hpref h.labels (fun n => A.lbl (π.e n))).mp hfull_win

end PrependHistory

/-! ### Lemma A.1: Minimum-history strategy compression -/

/-- Lemma A.1: If `W : (ℕ → C) → Prop` is prefix-independent and every graph of vertex/edge
universe `max u w_u` satisfying `W` admits a map into a well-ordered, target-down monotone,
`W`-sound target, then `W` is uniformly positional on every arena `A : Arena.{u, w_u, v} C`. -/
theorem min_history_strategy_compression {C : Type v}
    (A : Arena.{u, w_u, v} C) (W : (ℕ → C) → Prop)
    (hpref : PrefixIndependent W)
    (huniv : ∀ (G : LabeledGraph.{max u w_u, max u w_u, v} C),
      (∀ π : G.InfinitePath, W (fun n => G.lbl (π.e n))) →
      ∃ (U : Type (max u w_u + 1)) (_ : LinearOrder U) (_ : WellFoundedLT U)
        (EdgeU : U → U → C → Prop),
        (∀ x y y' a, EdgeU x y a → y' ≤ y → EdgeU x y' a) ∧
        (∀ (u : ℕ → U) (a : ℕ → C), (∀ n, EdgeU (u n) (u (n + 1)) (a n)) → W a) ∧
        ∃ φ : G.V → U, ∀ e : G.E, EdgeU (φ (G.src e)) (φ (G.tgt e)) (G.lbl e)) :
    UniformlyPositionalOn A W := by
  classical
  let Vwin := {v : A.V // WinsFrom A W v}
  let σ : Vwin → Strategy A := fun v =>
    Classical.choose (show ∃ s : Strategy A, StrategyWinsFrom A W s v.val from v.property)
  have hσ_win : ∀ v : Vwin, StrategyWinsFrom A W (σ v) v.val :=
    fun v => Classical.choose_spec
      (show ∃ s : Strategy A, StrategyWinsFrom A W s v.val from v.property)
  let TV : Type (max u w_u) :=
    Σ (v₀ : Vwin) (x : A.V), {h : History A v₀.val x // ConsistentHistory A (σ v₀) h}
  let TE : Type (max u w_u) :=
    Σ (t : TV), {e : A.E // A.src e = t.2.1 ∧
      ∀ heve : A.isEve t.2.1, e = ((σ t.1).move t.2.2.val heve).val}
  let T : LabeledGraph.{max u w_u, max u w_u, v} C :=
    { V := TV
      E := TE
      src := fun e => e.1
      tgt := fun e =>
        ⟨e.1.1, A.tgt e.2.val,
          ⟨History.snoc e.1.2.2.val e.2.val e.2.property.1,
            consistentHistory_snoc_iff.mpr ⟨e.1.2.2.property, e.2.property.2⟩⟩⟩
      lbl := fun e => A.lbl e.2.val }
  have hT_sat : ∀ πT : T.InfinitePath, W (fun n => T.lbl (πT.e n)) := by
    intro πT
    let πA : A.toLabeledGraph.InfinitePath :=
      { v := fun n => (πT.v n).2.1
        e := fun n => (πT.e n).2.val
        hsrc := fun n =>
          (πT.e n).2.property.1.trans (congrArg (fun t : TV => t.2.1) (πT.hsrc n))
        htgt := fun n =>
          congrArg (fun t : TV => t.2.1) (πT.htgt n) }
    let t₀ := πT.v 0
    have hπT_state : ∀ n : ℕ,
        Σ' (hv₀ : (πT.v n).1 = t₀.1),
          History.castStart (congrArg Subtype.val hv₀) (πT.v n).2.2.val =
            t₀.2.2.val.append (playHistory πA n) := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        obtain ⟨hv₀, hhist⟩ := ih
        have hsrc_n : (πT.e n).1 = πT.v n := πT.hsrc n
        have htgt_n : T.tgt (πT.e n) = πT.v (n + 1) := πT.htgt n
        have hv₀_succ : (πT.v (n + 1)).1 = t₀.1 := by
          have h1 : (T.tgt (πT.e n)).1 = (πT.e n).1.1 := rfl
          rw [htgt_n] at h1
          rw [h1, hsrc_n]
          exact hv₀
        refine ⟨hv₀_succ, ?_⟩
        have hsnoc_lem : ∀ (t₁ t₂ : TV) (eT : TE) (hsT : eT.1 = t₁) (htT : T.tgt eT = t₂)
            (hv1 : t₁.1 = t₀.1) (hv2 : t₂.1 = t₀.1),
            History.castStart (congrArg Subtype.val hv2) t₂.2.2.val =
              (congrArg (fun t : TV => t.2.1) htT) ▸
                History.snoc (History.castStart (congrArg Subtype.val hv1) t₁.2.2.val)
                  eT.2.val (eT.2.property.1.trans (congrArg (fun t : TV => t.2.1) hsT)) := by
          rintro _ _ ⟨⟨r_src, x_src, ⟨h_src, hcon_src⟩⟩, ⟨eA, hse, hoke⟩⟩ rfl rfl hv1 _
          dsimp only at hv1 ⊢
          cases hv1; rfl
        have hsnoc := hsnoc_lem (πT.v n) (πT.v (n + 1)) (πT.e n) hsrc_n htgt_n hv₀ hv₀_succ
        rw [hsnoc, hhist]
        exact (History.append_castEnd t₀.2.2.val (πA.htgt n)
          (History.snoc (playHistory πA n) (πA.e n) (πA.hsrc n))).symm
    have htail : ∀ (n : ℕ) (heve : A.isEve (πA.v n)),
        πA.e n = ((σ t₀.1).move
          (t₀.2.2.val.append (History.castStart rfl (playHistory πA n))) heve).val := by
      intro n heve
      obtain ⟨hv₀, hhist⟩ := hπT_state n
      have hstep_lem : ∀ (t₁ : TV) (eT : TE) (hsT : eT.1 = t₁) (hv1 : t₁.1 = t₀.1)
          (he : A.isEve t₁.2.1),
          eT.2.val = ((σ t₀.1).move
            (History.castStart (congrArg Subtype.val hv1) t₁.2.2.val) he).val := by
        rintro _ ⟨⟨r_src, x_src, ⟨h_src, hcon_src⟩⟩, ⟨eA, hse, hoke⟩⟩ rfl hv1 he
        dsimp only at hv1 ⊢
        cases hv1; exact hoke he
      have hstep := hstep_lem (πT.v n) (πT.e n) (πT.hsrc n) hv₀ heve
      change (πT.e n).2.val = _
      rw [hstep, hhist]
      rfl
    have hfull_con := prependHistory_consistent t₀.2.2.val πA rfl t₀.2.2.property htail
    have hfull_v0 := prependHistory_v0 t₀.2.2.val πA rfl
    have hfull_win := hσ_win t₀.1 (prependHistory t₀.2.2.val πA rfl) hfull_v0 hfull_con
    rw [prependHistory_labels t₀.2.2.val πA rfl] at hfull_win
    exact (hpref t₀.2.2.val.labels (fun n => A.lbl (πA.e n))).mp hfull_win
  obtain ⟨U, _, hWF, EdgeU, hmono, hsound, φ, hφ_edge⟩ := huniv T hT_sat
  have hnode_win : ∀ t : TV, WinsFrom A W t.2.1 :=
    fun t => winsFrom_of_consistentHistory hpref (hσ_win t.1) t.2.2.val t.2.2.property
  let fiber : A.V → Set U := fun x => {u : U | ∃ t : TV, t.2.1 = x ∧ φ t = u}
  have hfiber_ne : ∀ x : A.V, WinsFrom A W x → (fiber x).Nonempty := by
    intro x hx
    let t_init : TV := ⟨⟨x, hx⟩, x, ⟨.start, consistentHistory_start⟩⟩
    exact ⟨φ t_init, t_init, rfl, rfl⟩
  let mVal : ∀ x : A.V, WinsFrom A W x → U :=
    fun x hx => WellFounded.min hWF (fiber x) (hfiber_ne x hx)
  have hmVal_mem : ∀ x (hx : WinsFrom A W x), ∃ t : TV, t.2.1 = x ∧ φ t = mVal x hx :=
    fun x hx => WellFounded.min_mem hWF (fiber x) (hfiber_ne x hx)
  let tMin : ∀ x : A.V, WinsFrom A W x → TV := fun x hx => Classical.choose (hmVal_mem x hx)
  have htMin_x : ∀ x (hx : WinsFrom A W x), (tMin x hx).2.1 = x :=
    fun x hx => (Classical.choose_spec (hmVal_mem x hx)).1
  have htMin_val : ∀ x (hx : WinsFrom A W x), φ (tMin x hx) = mVal x hx :=
    fun x hx => (Classical.choose_spec (hmVal_mem x hx)).2
  have hmVal_le : ∀ x (hx : WinsFrom A W x) (t : TV), t.2.1 = x → mVal x hx ≤ φ t := by
    intro x hx t ht
    exact le_of_not_gt (WellFounded.not_lt_min hWF (fiber x) (x := φ t) ⟨t, ht, rfl⟩)
  let τ : PositionalStrategy A := fun x heve =>
    if hx : WinsFrom A W x then
      let t := tMin x hx
      let heve' : A.isEve t.2.1 := (htMin_x x hx).symm ▸ heve
      let e_out := (σ t.1).move t.2.2.val heve'
      ⟨e_out.val, e_out.property.trans (htMin_x x hx)⟩
    else
      let e_any := Classical.choose (A.no_sink x)
      ⟨e_any, Classical.choose_spec (A.no_sink x)⟩
  refine ⟨τ, fun v₀ hv₀ π hπ0 hπ_con => ?_⟩
  have hstep_win : ∀ (x : A.V) (hx : WinsFrom A W x) (e : A.E),
      A.src e = x → (∀ heve : A.isEve x, e = (τ x heve).val) →
      ∃ hy : WinsFrom A W (A.tgt e), EdgeU (mVal x hx) (mVal (A.tgt e) hy) (A.lbl e) := by
    intro x hx e hse hok
    let t := tMin x hx
    have htx : t.2.1 = x := htMin_x x hx
    have he_ok_t : ∀ heve : A.isEve t.2.1, e = ((σ t.1).move t.2.2.val heve).val := by
      intro heve
      have heve_x : A.isEve x := htx ▸ heve
      have h1 := hok heve_x
      dsimp only [τ] at h1
      simp only [hx, ↓reduceDIte] at h1
      exact h1
    let eT : T.E := ⟨t, ⟨e, hse.trans htx.symm, he_ok_t⟩⟩
    let t' : TV := T.tgt eT
    have ht'_x : t'.2.1 = A.tgt e := rfl
    have hy : WinsFrom A W (A.tgt e) := hnode_win t'
    refine ⟨hy, ?_⟩
    have hedge : EdgeU (φ t) (φ t') (A.lbl e) := hφ_edge eT
    rw [htMin_val x hx] at hedge
    exact hmono _ _ _ _ hedge (hmVal_le (A.tgt e) hy t' ht'_x)
  have hπ_win : ∀ n : ℕ, WinsFrom A W (π.v n) := by
    intro n
    induction n with
    | zero => exact hπ0.symm ▸ hv₀
    | succ n ih =>
      obtain ⟨hy, _⟩ := hstep_win (π.v n) ih (π.e n) (π.hsrc n) (fun heve => hπ_con n heve)
      exact (π.htgt n) ▸ hy
  have hU_path : ∀ n : ℕ,
      EdgeU (mVal (π.v n) (hπ_win n)) (mVal (π.v (n + 1)) (hπ_win (n + 1))) (A.lbl (π.e n)) := by
    intro n
    obtain ⟨hy, hedge⟩ :=
      hstep_win (π.v n) (hπ_win n) (π.e n) (π.hsrc n) (fun heve => hπ_con n heve)
    have htgt := π.htgt n
    have hmeq_lem : ∀ {a b : A.V} (eq : a = b) (ha : WinsFrom A W a) (hb : WinsFrom A W b),
        mVal a ha = mVal b hb := by
      rintro a _ rfl _ _; rfl
    have hmeq : mVal (A.tgt (π.e n)) hy = mVal (π.v (n + 1)) (hπ_win (n + 1)) :=
      hmeq_lem htgt hy (hπ_win (n + 1))
    rwa [← hmeq]
  exact hsound (fun n => mVal (π.v n) (hπ_win n)) (fun n => A.lbl (π.e n)) hU_path

/-! ### Finite disjunctions (`WExistsFin`) -/

/-- Partial sum along a finite family of weight functions `w : Fin d → C → ℤ`. -/
def partialSumFin {C : Type v} {d : ℕ} (w : Fin d → C → ℤ) (a : ℕ → C) (i : Fin d) : ℕ → ℤ
  | 0 => 0
  | n + 1 => partialSumFin w a i n + w i (a n)

/-- Finite disjunction of `d` sum-to-infinity objectives. -/
def WExistsFin {C : Type v} {d : ℕ} (w : Fin d → C → ℤ) (a : ℕ → C) : Prop :=
  ∃ i : Fin d, TendsToPosInf (partialSumFin w a i)

/-! ### Proposition 6.1: Adam's infinite-memory lower bound (1 vertex, 2 coordinates) -/

section AdamInfiniteMemory

/-- Two-coordinate weight family on `Bool`: `false ↦ (2, -1)` and `true ↦ (-1, 2)`. -/
def adamTwoWeight : Fin 2 → Bool → ℤ
  | ⟨0, _⟩, false => 2
  | ⟨0, _⟩, true => -1
  | ⟨1, _⟩, false => -1
  | ⟨1, _⟩, true => 2

/-- Single-vertex Adam-only arena with two self-loops labelled `false` and `true`. -/
def adamOneVertexArena : Arena.{0, 0, 0} Bool where
  V := Unit
  E := Bool
  src := fun _ => ()
  tgt := fun _ => ()
  lbl := id
  isEve := fun _ => False
  no_sink := fun _ => ⟨false, rfl⟩

/-- Deterministic finite-memory strategy for Adam on `adamOneVertexArena` with state type `Q`. -/
structure FiniteMemoryAdamStrategy (Q : Type*) where
  init : Q
  move : Q → Bool
  upd : Q → Bool → Q

/-- Memory state at step `n` under a deterministic finite-memory strategy `S`. -/
def FiniteMemoryAdamStrategy.state {Q : Type*} (S : FiniteMemoryAdamStrategy Q) : ℕ → Q
  | 0 => S.init
  | n + 1 => S.upd (S.state n) (S.move (S.state n))

/-- Infinite label word produced by `S` on `adamOneVertexArena`. -/
def FiniteMemoryAdamStrategy.playWord {Q : Type*} (S : FiniteMemoryAdamStrategy Q) (n : ℕ) : Bool :=
  S.move (S.state n)

/-- Cumulative start index `N_m = ∑_{k < m} 3^k` of stage `m`. -/
def adamBlockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => adamBlockStart m + 3 ^ m

theorem two_mul_adamBlockStart (m : ℕ) : 2 * adamBlockStart m + 1 = 3 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [adamBlockStart, Nat.pow_succ]
    omega

theorem le_adamBlockStart (m : ℕ) : m ≤ adamBlockStart m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hpow : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
    simp only [adamBlockStart]
    omega

theorem adamBlockStart_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    adamBlockStart m₁ ≤ adamBlockStart m₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have h1 := ih (Nat.le_add_right m₁ d)
    rw [Nat.add_succ, adamBlockStart]
    exact le_trans h1 (Nat.le_add_right _ _)

/-- Stage index containing step `t`. -/
def adamBlockIdx (t : ℕ) : ℕ :=
  Nat.find (show ∃ m : ℕ, t < adamBlockStart (m + 1) from
    ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (le_adamBlockStart (t + 1))⟩)

theorem adamBlockIdx_eq_of_bounds {m t : ℕ}
    (h1 : adamBlockStart m ≤ t) (h2 : t < adamBlockStart (m + 1)) :
    adamBlockIdx t = m := by
  apply le_antisymm
  · exact Nat.find_min' _ h2
  · by_contra hlt
    push Not at hlt
    have hle : adamBlockIdx t + 1 ≤ m := hlt
    have hm := adamBlockStart_mono hle
    have hlt' : t < adamBlockStart (adamBlockIdx t + 1) :=
      Nat.find_spec (show ∃ m : ℕ, t < adamBlockStart (m + 1) from
        ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (le_adamBlockStart (t + 1))⟩)
    omega

/-- Adam's infinite-memory winning play: during stage `m`, repeat `true` (if `m` even)
or `false` (if `m` odd) for `3^m` steps. -/
def adamWinWord (t : ℕ) : Bool :=
  decide (adamBlockIdx t % 2 = 0)

theorem partialSumFin_adamTwoWeight_le (a : ℕ → Bool) (i : Fin 2) :
    ∀ n : ℕ, partialSumFin adamTwoWeight a i n ≤ 2 * (n : ℤ)
  | 0 => by simp [partialSumFin]
  | n + 1 => by
    have ih := partialSumFin_adamTwoWeight_le a i n
    have hstep : adamTwoWeight i (a n) ≤ 2 := by
      rcases i with ⟨i, hi⟩
      match i, hi, a n with
      | 0, _, false => simp [adamTwoWeight]
      | 0, _, true => simp [adamTwoWeight]
      | 1, _, false => simp [adamTwoWeight]
      | 1, _, true => simp [adamTwoWeight]
    simp only [partialSumFin, Int.natCast_add, Int.natCast_one]
    omega

theorem partialSumFin_adamWinWord_even_drop (m : ℕ) (heven : m % 2 = 0) :
    ∀ r ≤ 3 ^ m,
      partialSumFin adamTwoWeight adamWinWord ⟨0, by decide⟩ (adamBlockStart m + r) =
        partialSumFin adamTwoWeight adamWinWord ⟨0, by decide⟩ (adamBlockStart m) - (r : ℤ)
  | 0, _ => by simp
  | r + 1, hr => by
    have ih := partialSumFin_adamWinWord_even_drop m heven r (by omega)
    have hidx : adamBlockIdx (adamBlockStart m + r) = m :=
      adamBlockIdx_eq_of_bounds (Nat.le_add_right _ _) (by simp only [adamBlockStart]; omega)
    have hlbl : adamWinWord (adamBlockStart m + r) = true := by
      simp [adamWinWord, hidx, heven]
    rw [Nat.add_succ, partialSumFin, ih, hlbl]
    simp only [adamTwoWeight, Int.natCast_add, Int.natCast_one]
    omega

theorem partialSumFin_adamWinWord_odd_drop (m : ℕ) (hodd : m % 2 = 1) :
    ∀ r ≤ 3 ^ m,
      partialSumFin adamTwoWeight adamWinWord ⟨1, by decide⟩ (adamBlockStart m + r) =
        partialSumFin adamTwoWeight adamWinWord ⟨1, by decide⟩ (adamBlockStart m) - (r : ℤ)
  | 0, _ => by simp
  | r + 1, hr => by
    have ih := partialSumFin_adamWinWord_odd_drop m hodd r (by omega)
    have hidx : adamBlockIdx (adamBlockStart m + r) = m :=
      adamBlockIdx_eq_of_bounds (Nat.le_add_right _ _) (by simp only [adamBlockStart]; omega)
    have hlbl : adamWinWord (adamBlockStart m + r) = false := by
      simp [adamWinWord, hidx, hodd]
    rw [Nat.add_succ, partialSumFin, ih, hlbl]
    simp only [adamTwoWeight, Int.natCast_add, Int.natCast_one]
    omega

theorem adamWinWord_not_winning_for_eve : ¬ WExistsFin adamTwoWeight adamWinWord := by
  rintro ⟨⟨i, hi_lt⟩, hi⟩
  obtain ⟨N, hN⟩ := hi 0
  match i, hi_lt with
  | 0, _ =>
    let m := 2 * N
    have heven : m % 2 = 0 := by omega
    have hge : N ≤ adamBlockStart (m + 1) := le_trans (by omega) (le_adamBlockStart (m + 1))
    have hpos := hN (adamBlockStart (m + 1)) hge
    have hdrop := partialSumFin_adamWinWord_even_drop m heven (3 ^ m) le_rfl
    have hup := partialSumFin_adamTwoWeight_le adamWinWord ⟨0, by decide⟩ (adamBlockStart m)
    have hsum := two_mul_adamBlockStart m
    have hsumZ : 2 * (adamBlockStart m : ℤ) + 1 = ((3 ^ m : ℕ) : ℤ) := by exact_mod_cast hsum
    change (0 : ℤ) ≤
      partialSumFin adamTwoWeight adamWinWord ⟨0, by decide⟩ (adamBlockStart m + 3 ^ m) at hpos
    omega
  | 1, _ =>
    let m := 2 * N + 1
    have hodd : m % 2 = 1 := by omega
    have hge : N ≤ adamBlockStart (m + 1) := le_trans (by omega) (le_adamBlockStart (m + 1))
    have hpos := hN (adamBlockStart (m + 1)) hge
    have hdrop := partialSumFin_adamWinWord_odd_drop m hodd (3 ^ m) le_rfl
    have hup := partialSumFin_adamTwoWeight_le adamWinWord ⟨1, by decide⟩ (adamBlockStart m)
    have hsum := two_mul_adamBlockStart m
    have hsumZ : 2 * (adamBlockStart m : ℤ) + 1 = ((3 ^ m : ℕ) : ℤ) := by exact_mod_cast hsum
    change (0 : ℤ) ≤
      partialSumFin adamTwoWeight adamWinWord ⟨1, by decide⟩ (adamBlockStart m + 3 ^ m) at hpos
    omega

theorem partialSumFin_adamTwoWeight_sum (a : ℕ → Bool) (t₀ : ℕ) :
    ∀ r : ℕ,
      (partialSumFin adamTwoWeight a ⟨0, by decide⟩ (t₀ + r) -
          partialSumFin adamTwoWeight a ⟨0, by decide⟩ t₀) +
      (partialSumFin adamTwoWeight a ⟨1, by decide⟩ (t₀ + r) -
          partialSumFin adamTwoWeight a ⟨1, by decide⟩ t₀) = (r : ℤ)
  | 0 => by simp
  | r + 1 => by
    have ih := partialSumFin_adamTwoWeight_sum a t₀ r
    have hadd : adamTwoWeight ⟨0, by decide⟩ (a (t₀ + r)) +
        adamTwoWeight ⟨1, by decide⟩ (a (t₀ + r)) = 1 := by
      cases a (t₀ + r) <;> rfl
    rw [Nat.add_succ, partialSumFin, partialSumFin]
    simp only [Int.natCast_add, Int.natCast_one]
    omega

theorem partialSumFin_adamTwoWeight_step_ge (a : ℕ → Bool) (i : Fin 2) (n : ℕ) :
    ∀ r : ℕ, partialSumFin adamTwoWeight a i n - (r : ℤ) ≤
      partialSumFin adamTwoWeight a i (n + r)
  | 0 => by simp
  | r + 1 => by
    have ih := partialSumFin_adamTwoWeight_step_ge a i n r
    have hstep : -1 ≤ adamTwoWeight i (a (n + r)) := by
      rcases i with ⟨i, hi⟩
      match i, hi, a (n + r) with
      | 0, _, false => simp [adamTwoWeight]
      | 0, _, true => simp [adamTwoWeight]
      | 1, _, false => simp [adamTwoWeight]
      | 1, _, true => simp [adamTwoWeight]
    change partialSumFin adamTwoWeight a i n - ((r + 1 : ℕ) : ℤ) ≤
      partialSumFin adamTwoWeight a i (n + r) + adamTwoWeight i (a (n + r))
    rw [Int.natCast_add, Int.natCast_one]
    omega

theorem partialSumFin_periodic_add {a : ℕ → Bool} {t₀ p : ℕ}
    (hper : ∀ n ≥ t₀, a (n + p) = a n) (i : Fin 2) :
    ∀ q : ℕ,
      partialSumFin adamTwoWeight a i (t₀ + q * p) =
        partialSumFin adamTwoWeight a i t₀ +
          (q : ℤ) * (partialSumFin adamTwoWeight a i (t₀ + p) -
            partialSumFin adamTwoWeight a i t₀)
  | 0 => by simp
  | q + 1 => by
    have ih := partialSumFin_periodic_add hper i q
    have hshift : ∀ r : ℕ,
        partialSumFin adamTwoWeight a i (t₀ + q * p + r) -
          partialSumFin adamTwoWeight a i (t₀ + q * p) =
        partialSumFin adamTwoWeight a i (t₀ + r) -
          partialSumFin adamTwoWeight a i t₀ := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        have hper_q : ∀ k : ℕ, a (t₀ + k * p + r) = a (t₀ + r) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            have heq : t₀ + (k + 1) * p + r = (t₀ + k * p + r) + p := by
              rw [Nat.succ_mul]; omega
            rw [heq, hper _ (by omega), ihk]
        rw [Nat.add_succ, Nat.add_succ, partialSumFin, partialSumFin, hper_q q]
        omega
    have heq : t₀ + (q + 1) * p = t₀ + q * p + p := by rw [Nat.succ_mul]; omega
    rw [heq]
    have hs := hshift p
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

/-- Elementary pigeonhole principle for sequences into `Fin k`. -/
theorem nat_pigeonhole_fin : ∀ (k : ℕ) (f : ℕ → Fin k), ∃ a b : ℕ, a < b ∧ f a = f b
  | 0, f => Fin.elim0 (f 0)
  | k + 1, f => by
    by_cases hhit : ∃ a : ℕ, (f a).val = k
    · obtain ⟨a, ha⟩ := hhit
      by_cases hhit2 : ∃ b : ℕ, a < b ∧ (f b).val = k
      · obtain ⟨b, hab, hb⟩ := hhit2
        exact ⟨a, b, hab, Fin.ext (ha.trans hb.symm)⟩
      · let g : ℕ → Fin k := fun n =>
          ⟨(f (a + 1 + n)).val, by
            have hlt : (f (a + 1 + n)).val < k + 1 := (f (a + 1 + n)).isLt
            have hne : (f (a + 1 + n)).val ≠ k := fun heq => hhit2 ⟨a + 1 + n, by omega, heq⟩
            omega⟩
        obtain ⟨x, y, hxy, hge⟩ := nat_pigeonhole_fin k g
        refine ⟨a + 1 + x, a + 1 + y, by omega, Fin.ext ?_⟩
        exact congrArg (fun z : Fin k => z.val) hge
    · let g : ℕ → Fin k := fun n =>
        ⟨(f n).val, by
          have hlt : (f n).val < k + 1 := (f n).isLt
          have hne : (f n).val ≠ k := fun heq => hhit ⟨n, heq⟩
          omega⟩
      obtain ⟨x, y, hxy, hge⟩ := nat_pigeonhole_fin k g
      exact ⟨x, y, hxy, Fin.ext (congrArg (fun z : Fin k => z.val) hge)⟩

/-- No deterministic finite-memory strategy wins for Adam on `adamOneVertexArena`. -/
theorem adam_finiteMemory_loses {Q : Type*} [Finite Q] (S : FiniteMemoryAdamStrategy Q) :
    WExistsFin adamTwoWeight S.playWord := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  obtain ⟨t₀, t₂, hlt, hfeq⟩ := nat_pigeonhole_fin k (fun n => e (S.state n))
  let p := t₂ - t₀
  have hp : 0 < p := by omega
  have hloop : S.state (t₀ + p) = S.state t₀ := by
    have h1 : t₀ + p = t₂ := by omega
    rw [h1]
    exact e.injective hfeq.symm
  have hstate_per : ∀ k : ℕ, S.state (t₀ + k + p) = S.state (t₀ + k) := by
    intro k
    induction k with
    | zero => simpa using hloop
    | succ k ih =>
      have h1 : t₀ + (k + 1) + p = (t₀ + k + p) + 1 := by omega
      have h2 : t₀ + (k + 1) = (t₀ + k) + 1 := by omega
      rw [h1, h2, FiniteMemoryAdamStrategy.state, FiniteMemoryAdamStrategy.state, ih]
  have hper : ∀ n ≥ t₀, S.playWord (n + p) = S.playWord n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [FiniteMemoryAdamStrategy.playWord, hstate_per k]
  let Δ₀ := partialSumFin adamTwoWeight S.playWord ⟨0, by decide⟩ (t₀ + p) -
    partialSumFin adamTwoWeight S.playWord ⟨0, by decide⟩ t₀
  let Δ₁ := partialSumFin adamTwoWeight S.playWord ⟨1, by decide⟩ (t₀ + p) -
    partialSumFin adamTwoWeight S.playWord ⟨1, by decide⟩ t₀
  have hsum : Δ₀ + Δ₁ = (p : ℤ) := partialSumFin_adamTwoWeight_sum S.playWord t₀ p
  have hex : ∃ i : Fin 2, (1 : ℤ) ≤
      partialSumFin adamTwoWeight S.playWord i (t₀ + p) -
        partialSumFin adamTwoWeight S.playWord i t₀ := by
    by_cases h0 : (1 : ℤ) ≤ Δ₀
    · exact ⟨⟨0, by decide⟩, h0⟩
    · exact ⟨⟨1, by decide⟩, by omega⟩
  obtain ⟨i, hΔ⟩ := hex
  refine ⟨i, fun B => ?_⟩
  let S0 := partialSumFin adamTwoWeight S.playWord i t₀
  refine ⟨t₀ + (B + p + S0.natAbs) * p, fun n hn => ?_⟩
  let q := (n - t₀) / p
  let r := (n - t₀) % p
  have hr_lt : r < p := Nat.mod_lt (n - t₀) hp
  have hn_eq : t₀ + q * p + r = n := by
    have hdm : p * q + r = n - t₀ := Nat.div_add_mod (n - t₀) p
    rw [Nat.mul_comm] at hdm
    omega
  have hq_ge : B + p + S0.natAbs ≤ q := by
    have hmul : (B + p + S0.natAbs) * p ≤ n - t₀ := by omega
    exact (Nat.le_div_iff_mul_le hp).mpr hmul
  have hstep := partialSumFin_adamTwoWeight_step_ge S.playWord i (t₀ + q * p) r
  rw [hn_eq] at hstep
  have hmul_q := partialSumFin_periodic_add hper i q
  have hqΔ : (q : ℤ) ≤ (q : ℤ) * (partialSumFin adamTwoWeight S.playWord i (t₀ + p) -
      partialSumFin adamTwoWeight S.playWord i t₀) := by
    have := Int.mul_le_mul_of_nonneg_left hΔ (Int.natCast_nonneg q)
    rwa [Int.mul_one] at this
  have hqZ : (B : ℤ) + (p : ℤ) + (S0.natAbs : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_ge
  have hrZ : (r : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr (le_of_lt hr_lt)
  have hS0 : -(S0.natAbs : ℤ) ≤ S0 := by omega
  omega

/-- Proposition 6.1 (Adam's infinite-memory lower bound on `adamOneVertexArena`):
1. Eve has no winning strategy from `()`, because Adam has an infinite-memory winning play;
2. Yet every deterministic finite-memory strategy for Adam loses to Eve. -/
theorem adam_infinite_memory_lower_bound :
    (¬ WinsFrom adamOneVertexArena (WExistsFin adamTwoWeight) ()) ∧
    (∀ (Q : Type*) [Finite Q] (S : FiniteMemoryAdamStrategy Q),
      WExistsFin adamTwoWeight S.playWord) := by
  refine ⟨?_, fun _ _ S => adam_finiteMemory_loses S⟩
  rintro ⟨σ, hwin⟩
  let π : adamOneVertexArena.toLabeledGraph.InfinitePath :=
    { v := fun _ => ()
      e := adamWinWord
      hsrc := fun _ => rfl
      htgt := fun _ => rfl }
  have hcon : PlayConsistent adamOneVertexArena σ π := fun _ heve => False.elim heve
  exact adamWinWord_not_winning_for_eve (hwin π rfl hcon)

end AdamInfiniteMemory

end PositionalUnions
