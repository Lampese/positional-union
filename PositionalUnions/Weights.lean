module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Push

/-!
# Integer Weight Families, Partial Sums, and `WExists`

Basic definitions and prefix-independence for countable families of integer edge weights
`w : ℕ → C → ℤ` and the objective `WExists w = {a | ∃ i, partialSum w a i → +∞}`.
-/

@[expose] public section

universe v

namespace PositionalUnions

/-- Cumulative sum along an infinite word `a : ℕ → C` in coordinate `i`. -/
def partialSum {C : Type v} (w : ℕ → C → ℤ) (a : ℕ → C) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => partialSum w a i n + w i (a n)

@[simp] theorem partialSum_zero {C : Type v} (w : ℕ → C → ℤ) (a : ℕ → C) (i : ℕ) :
    partialSum w a i 0 = 0 := rfl

@[simp] theorem partialSum_succ {C : Type v} (w : ℕ → C → ℤ) (a : ℕ → C) (i n : ℕ) :
    partialSum w a i (n + 1) = partialSum w a i n + w i (a n) := rfl

/-- Divergence to `+∞` for an integer sequence. -/
def TendsToPosInf (s : ℕ → ℤ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, (m : ℤ) ≤ s n

/-- The countable disjunction of sum-to-infinity objectives `W_∃`. -/
def WExists {C : Type v} (w : ℕ → C → ℤ) (a : ℕ → C) : Prop :=
  ∃ i : ℕ, TendsToPosInf (partialSum w a i)

theorem tendsToPosInf_add_const {s : ℕ → ℤ} (c : ℤ) :
    TendsToPosInf (fun n => s n + c) ↔ TendsToPosInf s := by
  constructor
  · intro h m
    obtain ⟨N, hN⟩ := h (m + c.natAbs)
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    dsimp only at this
    omega
  · intro h m
    obtain ⟨N, hN⟩ := h (m + c.natAbs)
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    dsimp only
    omega

theorem tendsToPosInf_shift {s : ℕ → ℤ} (k : ℕ) :
    TendsToPosInf (fun n => s (n + k)) ↔ TendsToPosInf s := by
  constructor
  · intro h m
    obtain ⟨N, hN⟩ := h m
    refine ⟨N + k, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_left k N) hn)
    have h1 : N ≤ d := by omega
    have := hN d h1
    dsimp only at this
    rwa [Nat.add_comm]
  · intro h m
    obtain ⟨N, hN⟩ := h m
    exact ⟨N, fun n hn => hN (n + k) (by omega)⟩

/-- Finite-word weight in coordinate `i`. -/
def listWeight {C : Type v} (w : ℕ → C → ℤ) (i : ℕ) : List C → ℤ
  | [] => 0
  | c :: cs => w i c + listWeight w i cs

@[simp] theorem listWeight_nil {C : Type v} (w : ℕ → C → ℤ) (i : ℕ) :
    listWeight w i [] = 0 := rfl

@[simp] theorem listWeight_cons {C : Type v} (w : ℕ → C → ℤ) (i : ℕ) (c : C) (cs : List C) :
    listWeight w i (c :: cs) = w i c + listWeight w i cs := rfl

theorem listWeight_append {C : Type v} (w : ℕ → C → ℤ) (i : ℕ) (u v : List C) :
    listWeight w i (u ++ v) = listWeight w i u + listWeight w i v := by
  induction u with
  | nil => simp
  | cons c cs ih => simp [ih]; omega

/-- Prepending a finite word `u` to an infinite word `a`. -/
def prependWord {C : Type v} (u : List C) (a : ℕ → C) (n : ℕ) : C :=
  if h : n < u.length then u[n] else a (n - u.length)

theorem partialSum_prependWord_prefix {C : Type v} (w : ℕ → C → ℤ) (u : List C) (a : ℕ → C)
    (i k : ℕ) (hk : k ≤ u.length) :
    partialSum w (prependWord u a) i k = listWeight w i (u.take k) := by
  induction k with
  | zero => simp
  | succ k ihk =>
    have hlt : k < u.length := Nat.lt_of_succ_le hk
    rw [partialSum_succ, ihk (Nat.le_of_lt hlt)]
    rw [List.take_succ_eq_append_getElem hlt, listWeight_append]
    simp [prependWord, hlt]

theorem partialSum_prependWord {C : Type v} (w : ℕ → C → ℤ) (u : List C) (a : ℕ → C) (i n : ℕ) :
    partialSum w (prependWord u a) i (u.length + n) =
      listWeight w i u + partialSum w a i n := by
  induction n with
  | zero =>
    simp only [partialSum_zero, add_zero]
    simpa using partialSum_prependWord_prefix w u a i u.length le_rfl
  | succ n ih =>
    rw [Nat.add_succ, partialSum_succ, ih, partialSum_succ]
    have hnot : ¬ (u.length + n < u.length) := by omega
    simp only [prependWord, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    omega

theorem WExists_prefix_independent {C : Type v} (w : ℕ → C → ℤ) (u : List C) (a : ℕ → C) :
    WExists w (prependWord u a) ↔ WExists w a := by
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
  · have h1 := (tendsToPosInf_shift u.length).mpr hi
    have h2 : (fun n => partialSum w (prependWord u a) i (n + u.length)) =
        (fun n => partialSum w a i n + listWeight w i u) := by
      funext n
      rw [Nat.add_comm, partialSum_prependWord]
      omega
    rw [h2] at h1
    exact (tendsToPosInf_add_const _).mp h1
  · have h1 := (tendsToPosInf_add_const (listWeight w i u)).mpr hi
    have h2 : (fun n => partialSum w (prependWord u a) i (n + u.length)) =
        (fun n => partialSum w a i n + listWeight w i u) := by
      funext n
      rw [Nat.add_comm, partialSum_prependWord]
      omega
    rw [← h2] at h1
    exact (tendsToPosInf_shift u.length).mp h1

end PositionalUnions
