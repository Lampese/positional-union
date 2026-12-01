module

public import PositionalUnions.FiniteCertificates

/-!
# Finite Lists Bounded by Energy (Lemma A.2)

A buffer at height `h` has `h + 1` slots. Unused slots hold the end symbol,
including all implicit slots beyond the buffer. Allowing internal end symbols
also gives a sound certificate; the slice maps use only end padding.
-/

@[expose] public section

universe v s

namespace PositionalUnions.FiniteList

open Filter
variable {C : Type v} {w : ℕ → C → ℤ}

def ScanStrict (W S : ℕ → Prop) : Prop := ∃ q, (∀ j < q, W j) ∧ S q
def ScanWeak (W S : ℕ → Prop) : Prop := ScanStrict W S ∨ ∀ q, W q

private theorem scan_at {W S : ℕ → Prop} (sub : ∀ j, S j → W j)
    (h : ScanWeak W S) (q : ℕ) (quiet : ∀ j < q, ¬ S j) : W q := by
  rcases h with ⟨j, hj, hs⟩ | hall
  · rcases lt_trichotomy j q with h | rfl | h
    · exact (quiet j h hs).elim
    · exact sub _ hs
    · exact hj _ h
  · exact hall q

private theorem scan_improve {W S W' S' : ℕ → Prop} (sub : ∀ j, S j → W j)
    (h : ScanWeak W S) (q : ℕ) (hw : ∀ j < q, W j → W' j)
    (hs : ∀ j < q, S j → S' j) (atq : W q → S' q) : ScanStrict W' S' := by
  rcases h with ⟨j, hj, hstrict⟩ | hall
  · rcases lt_trichotomy j q with h | rfl | h
    · exact ⟨j, fun l hl => hw _ (hl.trans h) (hj _ hl), hs _ h hstrict⟩
    · exact ⟨_, fun l hl => hw _ hl (hj _ hl), atq (sub _ hstrict)⟩
    · exact ⟨q, fun l hl => hw _ hl (hj _ (hl.trans h)), atq (hj _ h)⟩
  · exact ⟨q, fun l hl => hw _ hl (hall _), atq (hall _)⟩

/-- The accumulated slack is integer-valued, nondecreasing on the allowed tail,
and bounded above by recurrent low scores. -/
theorem energy_tail (a : ℕ → C) (i : ℕ) (h : ℕ → ℕ) (lose : ¬ WExists w a)
    (ok : ∀ᶠ n in atTop, (h (n + 1) : ℤ) ≤ h n + w i (a n)) :
    (∀ᶠ n in atTop, (h (n + 1) : ℤ) = h n + w i (a n)) ∧
    ∃ B : ℕ, ∃ᶠ n in atTop, h n ≤ B := by
  have nodiv : ¬ TendsToPosInf (partialSum w a i) := fun e => lose ⟨i, e⟩
  unfold TendsToPosInf at nodiv
  push Not at nodiv
  obtain ⟨b, hb⟩ := nodiv
  let d (n : ℕ) : ℤ := partialSum w a i n - h n
  obtain ⟨N, hN⟩ := eventually_atTop.1 ok
  have mono (x y : ℕ) (hx : N ≤ x) (hxy : x ≤ y) : d x ≤ d y := by
    induction y, hxy using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      apply ih.trans
      have := hN m (hx.trans hm)
      dsimp [d]
      omega
  have bound (n : ℕ) (hn : N ≤ n) : d n ≤ b := by
    obtain ⟨m, hm, low⟩ := hb n
    have := mono n m hn hm
    dsimp [d] at *
    omega
  let f (n : ℕ) := ((b : ℤ) - d n).toNat
  obtain ⟨z, hz⟩ := tail_constant f (eventually_atTop.2 ⟨N, fun n hn => by
    have := mono n (n + 1) hn (by omega)
    dsimp [f]
    omega⟩)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hz
  constructor
  · refine eventually_atTop.2 ⟨max N J, fun n hn => ?_⟩
    have h₁ := hJ n (by omega)
    have h₂ := hJ (n + 1) (by omega)
    have h₃ := bound n (by omega)
    have h₄ := bound (n + 1) (by omega)
    dsimp [f, d] at h₁ h₂ h₃ h₄
    omega
  · refine ⟨((b : ℤ) - d N).toNat, frequently_atTop.2 fun n => ?_⟩
    obtain ⟨m, hm, low⟩ := hb (max N n)
    have := mono N m le_rfl (by omega)
    refine ⟨m, by omega, ?_⟩
    dsimp [d] at *
    omega

namespace Buffer

variable (P : ℕ → Certificate.{v, s} w)

abbrev State := Σₗ h : ℕ, Lex (∀ q : Fin (h + 1), (P q.val).padded.X)

def slot (x : State P) (q : ℕ) : (P q).padded.X :=
  if h : q < x.1 + 1 then x.2 ⟨q, h⟩ else (P q).stop

def W (a : C) (x y : State P) (q : ℕ) :=
  (P q).padded.weak a (slot P x q) (slot P y q)
def S (a : C) (x y : State P) (q : ℕ) :=
  (P q).padded.strict a (slot P x q) (slot P y q)

def Edge (strict : Bool) (i : ℕ) (a : C) (x y : State P) : Prop :=
  (y.1 : ℤ) < x.1 + w i a ∨ ((y.1 : ℤ) = x.1 + w i a ∧
    (if strict then ScanStrict else ScanWeak) (W P a x y) (S P a x y))

theorem slot_lt {x y : State P} (h : x < y) :
    x.1 < y.1 ∨ (x.1 = y.1 ∧ ∃ q, (∀ j < q, slot P x j = slot P y j) ∧
      slot P x q < slot P y q) := by
  cases h with
  | left _ _ h => exact Or.inl h
  | @right i l r h =>
    obtain ⟨q, before, atq⟩ := h
    refine Or.inr ⟨rfl, q.val, fun j hj => ?_, ?_⟩
    · have hji := hj.trans q.isLt
      simpa [slot, hji] using before ⟨j, hji⟩ hj
    · simpa [slot, q.isLt] using atq

theorem allow {i a x y} (e : Edge P true i a x y) : Edge P false i a x y := by
  rcases e with h | ⟨h, hs⟩
  exacts [Or.inl h, Or.inr ⟨h, Or.inl hs⟩]

theorem source {i a x y z} (e : Edge P false i a x y) (h : x < z) :
    Edge P true i a z y := by
  rcases slot_lt P h with hz | ⟨hz, q, before, atq⟩
  · exact Or.inl (by rcases e with e | ⟨e, _⟩ <;> omega)
  rcases e with e | ⟨he, e⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨by omega, scan_improve (fun j => (P j).padded.allow) e q ?_ ?_ ?_⟩
  · intro j hj; simp only [W, before j hj]; exact id
  · intro j hj; simp only [S, before j hj]; exact id
  · exact fun hw => (P q).padded.source hw atq

theorem target {i a x y z} (e : Edge P false i a x y) (h : z < y) :
    Edge P true i a x z := by
  rcases slot_lt P h with hz | ⟨hz, q, before, atq⟩
  · exact Or.inl (by rcases e with e | ⟨e, _⟩ <;> omega)
  rcases e with e | ⟨he, e⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨by omega, scan_improve (fun j => (P j).padded.allow) e q ?_ ?_ ?_⟩
  · intro j hj; simp only [W, before j hj]; exact id
  · intro j hj; simp only [S, before j hj]; exact id
  · exact fun hw => (P q).padded.target hw atq

/-- Lemma A.2: On a losing path each finite prefix eventually has no strict comparisons.
At recurrent bounded heights the remaining slots all equal the end symbol.
An allowed scan can enter this all-end suffix only from another such suffix. -/
theorem stable (i : ℕ) (a : ℕ → C) (x : ℕ → State P) (lose : ¬ WExists w a)
    (path : ∀ᶠ n in atTop, Edge P false i (a n) (x n) (x (n + 1))) :
    ∀ᶠ n in atTop, ¬ Edge P true i (a n) (x n) (x (n + 1)) := by
  obtain ⟨tight, B, recurs⟩ := energy_tail a i (fun n => (x n).1) lose (path.mono fun n e => by
    rcases e with h | ⟨h, _⟩ <;> omega)
  let weak n := W P (a n) (x n) (x (n + 1))
  let strict n := S P (a n) (x n) (x (n + 1))
  have scan : ∀ᶠ n in atTop, ScanWeak (weak n) (strict n) := by
    filter_upwards [tight, path] with n ht e
    rcases e with h | ⟨_, h⟩
    · omega
    · exact h
  have quiet (k : ℕ) : ∀ᶠ n in atTop, ∀ j < k, ¬ strict n j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have wk : ∀ᶠ n in atTop, weak n k := by
        filter_upwards [scan, ih] with n e hs
        exact scan_at (fun j => (P j).padded.allow) e k hs
      have sk := (P k).padded.stable a (fun n => slot P (x n) k) lose wk
      filter_upwards [ih, sk] with n hn hk
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      exacts [hn j h, hk]
  let Done (n : ℕ) := ∀ q, B < q → slot P (x n) q = (P q).stop
  have often : ∃ᶠ n in atTop, Done n := recurs.mono fun n hn q hq => by
    simp [slot, show ¬ q < (x n).1 + 1 by omega]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((quiet (B + 1)).and scan)
  have back (n : ℕ) (hn : N ≤ n) (doneNext : Done (n + 1)) :
      Done n ∧ ¬ ScanStrict (weak n) (strict n) := by
    obtain ⟨calm, ok⟩ := hN n hn
    have noStrict (q) : ¬ strict n q := by
      by_cases hq : q ≤ B
      · exact calm _ (by omega)
      · dsimp [strict, S]
        rw [doneNext q (by omega)]
        exact Certificate.not_strict_stop
    refine ⟨fun q hq => ?_, fun ⟨q, _, hs⟩ => noStrict q hs⟩
    have hw := scan_at (fun j => (P j).padded.allow) ok q (fun j _ => noStrict j)
    change (P q).padded.weak _ _ _ at hw
    rw [doneNext q hq] at hw
    exact Certificate.into_stop hw
  have done (n) (hn : N ≤ n) : Done n := by
    obtain ⟨m, hm, hd⟩ := frequently_atTop.1 often n
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction l generalizing n with
    | zero => exact hd
    | succ l ih => exact (back n hn (ih (n + 1) (by omega) (by
        rwa [show n + 1 + l = n + (l + 1) by omega]))).1
  filter_upwards [tight, eventually_ge_atTop N] with n ht hn
  rintro (h | ⟨_, h⟩)
  · omega
  · exact (back n hn (done _ (by omega))).2 h

noncomputable def certificate (i : ℕ) : Certificate w where
  X := State P
  weak := Edge P false i
  strict := Edge P true i
  allow := allow P
  source := source P
  target := target P
  stable := stable P i

end Buffer
end PositionalUnions.FiniteList
