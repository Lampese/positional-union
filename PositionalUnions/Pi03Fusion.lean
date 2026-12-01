module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.SplitIfs

/-!
# Path and Cut Lemmas for Countable Unions of Π⁰₃ Objectives (Section 3)

Combinatorial lemmas from Section 3:
* Lemma 3.3 (`splice`): splicing backward-closed cut witnesses along infinitely many
  common-predecessor steps into a single infinite run.
* Lemma 3.4 (`descendingRows`): stability of lists with strictly decreasing rows.
* Lemma 3.5 (`nestedCuts`): strictly nested downward-closed cuts with predecessor steps
  from bounded boundary-graph traces.
-/

@[expose] public section

namespace PositionalUnions.Pi03Fusion

/-- Lemma 3.3 (Splicing cut witnesses): weak steps give predecessors, and infinitely many
steps with a common predecessor allow all finite backward traces to be joined into one path. -/
theorem splice {X : Type*} (E : ℕ → X → X → Prop) (A : ℕ → Set X)
    (weak : ∀ n y, y ∈ A (n + 1) → ∃ x ∈ A n, E n x y)
    (often : ∀ n, ∃ k, ∃ x ∈ A (n + k), ∀ y ∈ A (n + k + 1), E (n + k) x y) :
    ∃ p : ℕ → X, (∀ n, p n ∈ A n) ∧ ∀ n, E n (p n) (p (n + 1)) := by
  classical
  let Strong (n : ℕ) := ∃ x ∈ A n, ∀ y ∈ A (n + 1), E n x y
  have hit (n : ℕ) : ∃ k, Strong (n + k) := often n
  let delay (n : ℕ) := Nat.find (hit n)
  have decreases (n : ℕ) (hs : ¬ Strong n) : delay (n + 1) < delay n := by
    have h := Nat.find_spec (hit n)
    change Strong (n + delay n) at h
    have pos : 0 < delay n := by
      by_contra! hz
      have hz' : delay n = 0 := by omega
      exact hs (by simpa [hz'] using h)
    have next : Strong (n + 1 + (delay n - 1)) := by
      rwa [show n + 1 + (delay n - 1) = n + delay n by omega]
    have bound := Nat.find_min' (hit (n + 1)) next
    change delay (n + 1) ≤ delay n - 1 at bound
    omega
  let rel := measure delay
  let step (n : ℕ) (ih : ∀ m, rel.rel m n → {x // x ∈ A m}) : {x // x ∈ A n} :=
    if hs : Strong n then ⟨hs.choose, hs.choose_spec.1⟩
    else
      let y := ih (n + 1) (decreases n hs)
      let hx := weak n y.val y.property
      ⟨hx.choose, hx.choose_spec.1⟩
  let p (n : ℕ) : {x // x ∈ A n} := rel.wf.fix step n
  have unfold_p (n : ℕ) : p n = step n (fun m _ => p m) :=
    WellFounded.fix_eq rel.wf step n
  refine ⟨fun n => (p n).val, fun n => (p n).property, ?_⟩
  intro n
  change E n (p n).val (p (n + 1)).val
  by_cases hs : Strong n
  · have eq : (p n).val = hs.choose := by rw [unfold_p n]; simp [step, hs]
    rw [eq]
    exact hs.choose_spec.2 _ (p (n + 1)).property
  · have eq : (p n).val = (weak n _ (p (n + 1)).property).choose := by
      rw [unfold_p n]
      simp [step, hs]
    rw [eq]
    exact (weak n _ (p (n + 1)).property).choose_spec.2

/-- Lemma 3.4 (Stability of lists with decreasing cuts): each row eventually gives weak
steps and moving one row deeper decreases the target strictly, yielding a run with
infinitely many strict switches. -/
theorem descendingRows {X : Type*} [LT X] (weak strong : ℕ → X → X → Prop)
    (allow : ∀ n x y, strong n x y → weak n x y)
    (improve : ∀ n x y z, weak n x y → z < y → strong n x z)
    (row : ℕ → ℕ → X)
    (ready : ∀ q, ∃ t, ∀ n ≥ t,
      weak n (row q n) (row q (n + 1)) ∧ row (q + 1) (n + 1) < row q (n + 1)) :
    ∃ p : ℕ → X, (∃ t, ∀ n ≥ t, weak n (p n) (p (n + 1))) ∧
      ∀ t, ∃ n ≥ t, strong n (p n) (p (n + 1)) := by
  classical
  choose threshold good using ready
  let depth : ℕ → ℕ := Nat.rec 0 (fun n q =>
    if threshold (q + 1) ≤ n + 1 then q + 1 else q)
  have update (n : ℕ) : depth (n + 1) =
      if threshold (depth n + 1) ≤ n + 1 then depth n + 1 else depth n := rfl
  have available (n : ℕ) : depth n = 0 ∨ threshold (depth n) ≤ n := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [update]
      split_ifs with h
      · exact Or.inr h
      · exact ih.imp_right Nat.le_succ_of_le
  have usable (n : ℕ) (hn : threshold 0 ≤ n) : threshold (depth n) ≤ n := by
    rcases available n with h | h
    · simpa [h] using hn
    · exact h
  let p (n : ℕ) := row (depth n) n
  have advance (n : ℕ) (hl : threshold 0 ≤ n)
      (h : threshold (depth n + 1) ≤ n + 1) : strong n (p n) (p (n + 1)) := by
    obtain ⟨hw, ht⟩ := good (depth n) n (usable n hl)
    simpa only [p, update n, ite_eq_left h] using improve n _ _ _ hw ht
  refine ⟨p, ⟨threshold 0, ?_⟩, ?_⟩
  · intro n hn
    by_cases h : threshold (depth n + 1) ≤ n + 1
    · exact allow n _ _ (advance n hn h)
    · simpa only [p, update n, ite_eq_right h] using (good (depth n) n (usable n hn)).1
  · intro t
    let b := max t (threshold 0)
    have event : ∃ n ≥ b, threshold (depth n + 1) ≤ n + 1 := by
      by_contra! no
      have stays (n : ℕ) (hn : b ≤ n) : depth n = depth b := by
        induction n, hn using Nat.le_induction with
        | base => rfl
        | succ n hn ih => rw [update, ite_eq_right (not_le.mpr (no n hn)), ih]
      let n := max b (threshold (depth b + 1))
      have hn : b ≤ n := le_max_left _ _
      have ht : threshold (depth b + 1) ≤ n := le_max_right _ _
      have bad := no n hn
      rw [stays n hn] at bad
      omega
    obtain ⟨n, hn, h⟩ := event
    exact ⟨n, (le_max_left _ _).trans hn, advance n ((le_max_right _ _).trans hn) h⟩

/-- A labelled path whose vertices all lie at or above a given floor. -/
inductive Above {C V : Type*} (E : C → V → V → Prop) (h : V → ℕ) (q : ℕ) :
    V → List C → V → Prop where
  | nil {v} : q ≤ h v → Above E h q v [] v
  | cons {a v u w l} : q ≤ h v → E a v u → Above E h q u l w → Above E h q v (a :: l) w

/-- Reachability by an exact finite word in the ordered target. -/
def Trace {C P : Type*} (R : C → P → P → Prop) : List C → P → P → Prop
  | [], x, y => x = y
  | a :: l, x, y => ∃ m, R a x m ∧ Trace R l m y

/-- Lemma 3.5 (Nested cuts at a vertex): bounded traces furnished by the boundary graph
yield strictly nested downward-closed cuts admitting predecessors along every edge at a
common floor. -/
theorem nestedCuts {C V P : Type*} [LinearOrder P] [WellFoundedLT P]
    (E : C → V → V → Prop) (h : V → ℕ) (R : C → P → P → Prop)
    (down : ∀ a x y z, R a x y → z ≤ y → R a x z)
    (cap bump : V → ℕ → P)
    (gap : ∀ v q, q < h v → cap v (q + 1) < bump v q)
    (bounded : ∀ {q v l u}, Above E h q v l u → q < h u →
      ∃ x ≤ cap v q, Trace R l x (bump u q)) :
    ∃ X : ℕ → V → Set P,
      (∀ q v x y, x ∈ X q v → y ≤ x → y ∈ X q v) ∧
      (∀ q v, q < h v → X (q + 1) v ⊂ X q v) ∧
      ∀ {q a v u}, q ≤ h v → q ≤ h u → E a v u →
        ∀ y ∈ X q u, ∃ x ∈ X q v, R a x y := by
  classical
  let X (q : ℕ) (v : V) : Set P := {y | ∃ l u, Above E h q v l u ∧ q < h u ∧
    ∀ x, Trace R l x (bump u q) → y ≤ x}
  have lower (q v x y) (hx : x ∈ X q v) (hy : y ≤ x) : y ∈ X q v := by
    obtain ⟨l, u, path, hu, least⟩ := hx
    exact ⟨l, u, path, hu, fun m hm => hy.trans (least m hm)⟩
  have bound {q v x} (hx : x ∈ X q v) : x ≤ cap v q := by
    obtain ⟨l, u, path, hu, least⟩ := hx
    obtain ⟨m, hm, trace⟩ := bounded path hu
    exact (least m trace).trans hm
  have atBump {q v} (hv : q < h v) : bump v q ∈ X q v := by
    refine ⟨[], v, .nil hv.le, hv, ?_⟩
    intro x hx
    exact (show x = bump v q from hx).ge
  refine ⟨X, lower, ?_, ?_⟩
  · intro q v hv
    refine ⟨fun x hx => lower q v _ x (atBump hv) ((bound hx).trans (gap v q hv).le), ?_⟩
    intro subset
    exact (not_le_of_gt (gap v q hv)) (bound (subset (atBump hv)))
  · intro q a v u hv _ e y hy
    obtain ⟨l, w, path, hw, least⟩ := hy
    have extended := Above.cons hv e path
    let S : Set P := {x | Trace R (a :: l) x (bump w q)}
    obtain ⟨b, _, hb⟩ := bounded extended hw
    have ne : S.Nonempty := ⟨b, hb⟩
    let m := wellFounded_lt.min S ne
    obtain ⟨z, edge, rest⟩ := wellFounded_lt.min_mem S ne
    refine ⟨m, ⟨a :: l, w, extended, hw, fun x hx => ?_⟩, down a m z y edge (least z rest)⟩
    exact le_of_not_gt (wellFounded_lt.not_lt_min S (show x ∈ S from hx))

end PositionalUnions.Pi03Fusion
