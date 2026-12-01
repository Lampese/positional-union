module

public import PositionalUnions.Graphs
public import Mathlib.Order.Sigma
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.DFinsupp.WellFounded

/-!
# Ordered Certificates for the Finite-List Proof (Appendix A)

Weak and strict relations encode the three outcomes of a comparison. Soundness
is stated on tails so the same word can be used when projecting a path.
-/

@[expose] public section

universe u v s t

namespace PositionalUnions.FiniteList

open Filter

structure Certificate {C : Type v} (w : ℕ → C → ℤ) where
  X : Type s
  [order : LinearOrder X]
  [wf : WellFoundedLT X]
  weak : C → X → X → Prop
  strict : C → X → X → Prop
  allow : ∀ {a x y}, strict a x y → weak a x y
  source : ∀ {a x y z}, weak a x y → x < z → strict a z y
  target : ∀ {a x y z}, weak a x y → z < y → strict a x z
  stable : ∀ (a : ℕ → C) (x : ℕ → X), ¬ WExists w a →
    (∀ᶠ n in atTop, weak (a n) (x n) (x (n + 1))) →
    ∀ᶠ n in atTop, ¬ strict (a n) (x n) (x (n + 1))

attribute [instance] Certificate.order Certificate.wf

variable {C : Type v} {w : ℕ → C → ℤ}

/-- Target-down monotonicity of the strict transition relation of a certificate. -/
theorem Certificate.strict_target_mono (P : Certificate.{v, s} w) {a x y z}
    (h : P.strict a x y) (hle : z ≤ y) : P.strict a x z := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  exacts [P.target (P.allow h) hlt, h]

/-- Soundness of the strict transition relation of a certificate for `WExists w`. -/
theorem Certificate.strict_sound (P : Certificate.{v, s} w) (a : ℕ → C) (x : ℕ → P.X)
    (steps : ∀ n, P.strict (a n) (x n) (x (n + 1))) : WExists w a := by
  by_contra lose
  have quiet := P.stable a x lose (.of_forall fun n => P.allow (steps n))
  obtain ⟨n, hn⟩ := quiet.exists
  exact hn (steps n)

/-- An eventually descending sequence in a well-order reaches its least tail value. -/
theorem tail_constant {α : Type*} [LinearOrder α] [WellFoundedLT α] (f : ℕ → α)
    (hf : ∀ᶠ n in atTop, f (n + 1) ≤ f n) : ∃ b, ∀ᶠ n in atTop, f n = b := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  let S := f '' Set.Ici N
  have hne : S.Nonempty := ⟨f N, N, Set.mem_Ici.mpr le_rfl, rfl⟩
  obtain ⟨j, hj, he⟩ := wellFounded_lt.min_mem S hne
  change N ≤ j at hj
  refine ⟨f j, eventually_atTop.2 ⟨j, fun m hm => ?_⟩⟩
  apply le_antisymm
  · induction m, hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n (hj.trans hn)).trans ih
  · rw [he]
    exact le_of_not_gt (wellFounded_lt.not_lt_min S ⟨m, hj.trans hm, rfl⟩)

namespace Certificate

def trivial (w : ℕ → C → ℤ) : Certificate.{v, s} w where
  X := PUnit
  weak := fun _ _ _ => True
  strict := fun _ _ _ => False
  allow := False.elim
  source := by simp
  target := by simp
  stable := by simp

/-- Well-foundedness of the dependent, state-first lexicographic sum. -/
instance sigmaWF {ι : Type t} [LinearOrder ι] [WellFoundedLT ι] {β : ι → Type s}
    [∀ i, LinearOrder (β i)] [∀ i, WellFoundedLT (β i)] :
    WellFoundedLT (Σₗ i, β i) := by
  constructor
  rintro ⟨i, x⟩
  induction i using (wellFounded_lt (α := ι)).induction with
  | h i ih =>
    induction x using (wellFounded_lt (α := β i)).induction with
    | h x jh =>
      constructor
      intro y hy
      cases hy with
      | left _ _ h => exact ih _ h _
      | right _ _ h => exact jh _ h

variable {ι : Type t} [LinearOrder ι] (P : ι → Certificate.{v, s} w)

def sumRel (R : ∀ i, C → (P i).X → (P i).X → Prop) (a : C)
    (x y : Σₗ i, (P i).X) : Prop :=
  Sigma.Lex (· < ·) (fun i v u => R i a u v) y x

theorem sum_index {R a x y} (e : sumRel P R a x y) : y.1 ≤ x.1 := by
  cases e with
  | left _ _ h => exact h.le
  | right => rfl

theorem sum_same {R a i} {x y : (P i).X} :
    sumRel P R a ⟨i, x⟩ ⟨i, y⟩ ↔ R i a x y := by
  constructor
  · intro e
    cases e with
    | left _ _ h => exact (lt_irrefl _ h).elim
    | right _ _ h => exact h
  · intro h
    exact Sigma.Lex.right _ _ h

def orderedSum [WellFoundedLT ι] : Certificate w where
  X := Σₗ i, (P i).X
  weak := sumRel P (fun i => (P i).weak)
  strict := sumRel P (fun i => (P i).strict)
  allow := fun e => e.mono_right fun i _ _ => (P i).allow
  source := by
    intro a x y z e h
    cases h with
    | left _ _ h => exact .left _ _ (lt_of_le_of_lt (sum_index P e) h)
    | right _ _ h =>
      cases e with
      | left _ _ g => exact .left _ _ g
      | right _ _ g => exact .right _ _ ((P _).source g h)
  target := by
    intro a x y z e h
    cases h with
    | left _ _ h => exact .left _ _ (lt_of_lt_of_le h (sum_index P e))
    | right _ _ h =>
      cases e with
      | left _ _ g => exact .left _ _ g
      | right _ _ g => exact .right _ _ ((P _).target g h)
  stable := by
    intro a x lose path
    obtain ⟨i, hi⟩ := tail_constant (fun n => (x n).1) (path.mono fun _ => sum_index P)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hi
    let y (n : ℕ) : (P i).X :=
      if h : (x n).1 = i then h ▸ (x n).2 else (hN N le_rfl) ▸ (x N).2
    have rep (n) (h : N ≤ n) : x n = (⟨i, y n⟩ : Σₗ j, (P j).X) := by
      dsimp [y]
      simp only [hN n h, ↓reduceDIte]
      exact Sigma.ext (hN n h) (by simp)
    have tail : ∀ᶠ n : ℕ in atTop, N ≤ n := eventually_ge_atTop N
    have hweak : ∀ᶠ n in atTop, (P i).weak (a n) (y n) (y (n + 1)) := by
      filter_upwards [path, tail] with n e hn
      rw [rep n hn, rep (n + 1) (by omega)] at e
      exact (sum_same P).mp e
    filter_upwards [(P i).stable a y lose hweak, tail] with n e hn
    rw [rep n hn, rep (n + 1) (by omega)]
    exact fun hs => e ((sum_same P).mp hs)

/-- Scan the certificate first and the marker tag second. -/
def tagged (Q : Certificate.{v, s} w) : Certificate w where
  X := Q.X ×ₗ ℕ
  weak a x y := Q.strict a x.1 y.1 ∨ Q.weak a x.1 y.1 ∧ y.2 ≤ x.2
  strict a x y := Q.strict a x.1 y.1 ∨ Q.weak a x.1 y.1 ∧ y.2 < x.2
  allow := fun e => e.imp_right fun h => ⟨h.1, h.2.le⟩
  source := by
    intro a x y z e h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨he, h⟩
    · exact Or.inl (Q.source (e.elim Q.allow And.left) h)
    · change x.1 = z.1 at he
      rw [← he]
      exact e.imp_right fun p => ⟨p.1, lt_of_le_of_lt p.2 h⟩
  target := by
    intro a x y z e h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨he, h⟩
    · exact Or.inl (Q.target (e.elim Q.allow And.left) h)
    · change z.1 = y.1 at he
      rw [he]
      exact e.imp_right fun p => ⟨p.1, lt_of_lt_of_le h p.2⟩
  stable := by
    intro a x lose path
    have quiet := Q.stable a (fun n => (x n).1) lose
      (path.mono fun _ e => e.elim Q.allow And.left)
    obtain ⟨b, hb⟩ := tail_constant (fun n => (x n).2)
      ((path.and quiet).mono fun _ e => (e.1.resolve_left e.2).2)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    filter_upwards [quiet, eventually_ge_atTop N] with n hn h
    rintro (hs | ⟨_, lt⟩)
    · exact hn hs
    · have := hN n h
      have := hN (n + 1) (by omega)
      omega

/-- A last summand supplies the end symbol. -/
def padFamily (Q : Certificate.{v, s} w) : Bool → Certificate.{v, s} w
  | false => Q
  | true => trivial w

def padded (Q : Certificate.{v, s} w) := orderedSum (padFamily Q)

def real (Q : Certificate.{v, s} w) (x : Q.X) : Q.padded.X := ⟨false, x⟩
def stop (Q : Certificate.{v, s} w) : Q.padded.X := ⟨true, PUnit.unit⟩

variable {Q : Certificate.{v, s} w}

theorem real_weak {a x y} : Q.padded.weak a (Q.real x) (Q.real y) ↔ Q.weak a x y :=
  sum_same (padFamily Q)
theorem real_strict {a x y} : Q.padded.strict a (Q.real x) (Q.real y) ↔ Q.strict a x y :=
  sum_same (padFamily Q)
theorem stop_real (a) (x : Q.X) : Q.padded.strict a Q.stop (Q.real x) :=
  Sigma.Lex.left _ _ (by decide : false < true)
theorem stop_stop (a) : Q.padded.weak a Q.stop Q.stop :=
  (sum_same (padFamily Q)).2 True.intro
theorem into_stop {a x} (h : Q.padded.weak a x Q.stop) : x = Q.stop := by
  obtain ⟨b, y⟩ := x
  cases b with
  | false => exact False.elim (by have := sum_index _ h; exact (by decide : ¬ true ≤ false) this)
  | true => cases y; rfl
theorem not_strict_stop {a x} : ¬ Q.padded.strict a x Q.stop := by
  intro h
  have e := into_stop (Q.padded.allow h)
  subst x
  exact (sum_same (padFamily Q)).1 h

end Certificate
end PositionalUnions.FiniteList
