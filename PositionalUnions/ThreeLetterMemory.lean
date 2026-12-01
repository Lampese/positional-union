module

public import PositionalUnions.BorelCompleteness
import Mathlib.Tactic.Linarith

/-! # Opponent memory for the three-letter complete objective

The two cycles from the hub are labelled ab and bccc. Some path defeats
every coordinate, while every ultimately periodic path has positive drift in
one coordinate. A finite controller on this arena always produces such a path.
-/

@[expose] public section

namespace PositionalUnions.ThreeLetterMemory

inductive Vertex | hub | shortEnd | longOne | longTwo | longThree
  deriving DecidableEq

instance : Fintype Vertex where
  elems := {.hub, .shortEnd, .longOne, .longTwo, .longThree}
  complete v := by cases v <;> decide

inductive Edge | shortA | shortB | longB | firstC | secondC | thirdC
  deriving DecidableEq

instance : Fintype Edge where
  elems := {.shortA, .shortB, .longB, .firstC, .secondC, .thirdC}
  complete e := by cases e <;> decide

def Edge.src : Edge → Vertex
  | .shortA | .longB => .hub
  | .shortB => .shortEnd
  | .firstC => .longOne
  | .secondC => .longTwo
  | .thirdC => .longThree

def Edge.tgt : Edge → Vertex
  | .shortA => .shortEnd
  | .shortB | .thirdC => .hub
  | .longB => .longOne
  | .firstC => .longTwo
  | .secondC => .longThree

def Edge.label : Edge → ThreeLabel
  | .shortA => .a
  | .shortB | .longB => .b
  | .firstC | .secondC | .thirdC => .c

def arena : Arena ThreeLabel where
  V := Vertex
  E := Edge
  src := Edge.src
  tgt := Edge.tgt
  lbl := Edge.label
  isEve _ := False
  no_sink v := by cases v <;> first
    | exact ⟨.shortA, rfl⟩ | exact ⟨.shortB, rfl⟩ | exact ⟨.firstC, rfl⟩
    | exact ⟨.secondC, rfl⟩ | exact ⟨.thirdC, rfl⟩

abbrev Play := arena.toLabeledGraph.InfinitePath

def word (π : Play) (n : ℕ) : ThreeLabel := Edge.label (π.e n)

/-! For the losing path, group two short cycles or one long cycle into four
edges. Both choices start and end at the hub. -/

private def blockEdge : Bool → ℕ → Edge
  | true, 0 | true, 2 => .shortA
  | true, _ => .shortB
  | false, 0 => .longB
  | false, 1 => .firstC
  | false, 2 => .secondC
  | false, _ => .thirdC

private def chosenEdge (pick : ℕ → Bool) (n : ℕ) : Edge :=
  blockEdge (pick (n / 4)) (n % 4)

private theorem chosenEdge_at (pick : ℕ → Bool) (k r : ℕ) (hr : r < 4) :
    chosenEdge pick (4 * k + r) = blockEdge (pick k) r := by
  have hd : (4 * k + r) / 4 = k := by omega
  have hm : (4 * k + r) % 4 = r := by omega
  simp [chosenEdge, hd, hm]

private def blockPlay (pick : ℕ → Bool) : Play where
  v n := (chosenEdge pick n).src
  e := chosenEdge pick
  hsrc _ := rfl
  htgt n := by
    change (chosenEdge pick n).tgt = (chosenEdge pick (n + 1)).src
    let k := n / 4
    have off : n = 4 * k + 0 ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 := by dsimp [k]; omega
    rcases off with h | h | h | h
    all_goals rw [h, chosenEdge_at pick _ _ (by decide)]
    · rw [chosenEdge_at pick k 1 (by decide)]; cases pick k <;> rfl
    · rw [chosenEdge_at pick k 2 (by decide)]; cases pick k <;> rfl
    · rw [chosenEdge_at pick k 3 (by decide)]; cases pick k <;> rfl
    · rw [show 4 * k + 3 + 1 = 4 * (k + 1) + 0 by omega, chosenEdge_at pick _ 0 (by decide)]
      cases pick k <;> cases pick (k + 1) <;> rfl

private theorem block_gain (pick : ℕ → Bool) (j k : ℕ) :
    let S := partialSum threeWeight (word (blockPlay pick)) j
    let J : ℤ := j + 1
    S (4 * (k + 1)) = S (4 * k) + if pick k then 2 * (J ^ 2 - 2 * J) else 3 - 2 * J := by
  dsimp only
  rw [show 4 * (k + 1) = 4 * k + 4 by omega]
  simp only [partialSum_succ, word, blockPlay]
  change _ + threeWeight j (chosenEdge pick (4 * k + 0)).label +
    threeWeight j (chosenEdge pick (4 * k + 1)).label +
    threeWeight j (chosenEdge pick (4 * k + 2)).label +
    threeWeight j (chosenEdge pick (4 * k + 3)).label = _
  rw [chosenEdge_at pick k 0 (by decide), chosenEdge_at pick k 1 (by decide),
    chosenEdge_at pick k 2 (by decide), chosenEdge_at pick k 3 (by decide)]
  cases pick k <;> simp [blockEdge, Edge.label, threeWeight] <;> omega

private theorem score_upper (a : ℕ → ThreeLabel) (j n : ℕ) :
    partialSum threeWeight a j n ≤ (n : ℤ) * ((j : ℤ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : threeWeight j (a n) ≤ ((j : ℤ) + 1) ^ 2 := by
      cases a n <;> simp [threeWeight] <;> nlinarith [sq_nonneg (j : ℤ), Int.natCast_nonneg j]
    rw [partialSum_succ, Nat.cast_succ, add_one_mul]
    exact add_le_add ih h

/-- Stage s takes enough blocks to erase any accumulated gain in its coordinate. -/
private def stageStart : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageStart s + (4 * stageStart s * ((Nat.unpair s).1 + 1) ^ 2 + 1)

private theorem starts_increase : StrictMono stageStart :=
  strictMono_nat_of_lt_succ fun s => by rw [stageStart]; omega

private def stageAt (n : ℕ) : ℕ :=
  Nat.find (show ∃ s, n < stageStart (s + 1) from ⟨n, (Nat.lt_succ_self n).trans_le
    (starts_increase.id_le (n + 1))⟩)

private theorem stageAt_eq {n s : ℕ} (lo : stageStart s ≤ n) (hi : n < stageStart (s + 1)) :
    stageAt n = s := by
  apply le_antisymm
  · unfold stageAt
    exact Nat.find_min' _ hi
  · by_contra! h
    have first : n < stageStart (stageAt n + 1) := by
      unfold stageAt
      exact Nat.find_spec (p := fun s => n < stageStart (s + 1)) _
    exact (not_lt_of_ge lo) (first.trans_le (starts_increase.monotone h))

private def pickBlock (n : ℕ) : Bool := decide ((Nat.unpair (stageAt n)).1 = 0)

private theorem stage_drop (s : ℕ) :
    partialSum threeWeight (word (blockPlay pickBlock)) (Nat.unpair s).1
      (4 * stageStart (s + 1)) ≤ 0 := by
  let j := (Nat.unpair s).1
  let S := partialSum threeWeight (word (blockPlay pickBlock)) j
  let length := 4 * stageStart s * (j + 1) ^ 2 + 1
  have end_eq : stageStart (s + 1) = stageStart s + length := rfl
  have descend (r) (hr : r ≤ length) : S (4 * (stageStart s + r)) ≤ S (4 * stageStart s) - r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have previous := ih (by omega)
      have at_stage : stageAt (stageStart s + r) = s :=
        stageAt_eq (by omega) (by rw [end_eq]; omega)
      have chosen : pickBlock (stageStart s + r) = decide (j = 0) := by
        simp [pickBlock, at_stage, j]
      have gain := block_gain pickBlock j (stageStart s + r)
      change S (4 * (stageStart s + r + 1)) = S (4 * (stageStart s + r)) + _ at gain
      rw [chosen, Nat.add_assoc (stageStart s) r 1] at gain
      cases hj : j with
      | zero => simp [hj] at gain; push_cast; omega
      | succ d => simp [hj] at gain; push_cast; omega
  have h := descend length le_rfl
  have bound := score_upper (word (blockPlay pickBlock)) j (4 * stageStart s)
  change S (4 * stageStart s) ≤ _ at bound
  have lenZ : (length : ℤ) = (4 * (stageStart s : ℤ)) * ((j : ℤ) + 1) ^ 2 + 1 := by
    simp [length]
  change S (4 * stageStart (s + 1)) ≤ 0
  rw [end_eq]
  push_cast at bound
  omega

private theorem losing_play : ¬ WExists threeWeight (word (blockPlay pickBlock)) := by
  rintro ⟨j, hj⟩
  obtain ⟨N, hN⟩ := hj 1
  let s := Nat.pair j N
  have hs : (Nat.unpair s).1 = j := by simp [s]
  have hlate : N ≤ 4 * stageStart (s + 1) := by
    have := Nat.right_le_pair j N
    have bound : s + 1 ≤ stageStart (s + 1) := starts_increase.id_le (s + 1)
    change N ≤ s at this
    omega
  have h := stage_drop s
  rw [hs] at h
  exact (by have := hN _ hlate; omega)

/-! On the long cycle, four times the first score increases by one per edge
up to a vertex potential. This accounts for periods starting inside a cycle. -/

private def potential : Vertex → ℤ
  | .hub => 0
  | .shortEnd => 9
  | .longOne => -9
  | .longTwo => -6
  | .longThree => -3

private theorem potential_step (e : Edge) (quiet : e.label ≠ .a) :
    4 * threeWeight 0 e.label = 1 + potential e.tgt - potential e.src := by
  cases e <;> first | exact (quiet rfl).elim | decide

private theorem count_pos {l : List ThreeLabel} (occurs : ThreeLabel.a ∈ l) :
    0 < countThree .a l := by
  induction l with
  | nil => simp at occurs
  | cons letter l ih =>
    rcases List.mem_cons.mp occurs with h | h
    · subst letter; simp [countThree]
    · have := ih h
      simp only [countThree]
      split <;> omega

private theorem period_gain (π : Play) {t p : ℕ} (hp : 0 < p) (back : π.e (t + p) = π.e t) :
    ∃ j, partialSum threeWeight (word π) j t < partialSum threeWeight (word π) j (t + p) := by
  let letters := (List.range p).map fun r => word π (t + r)
  have len : letters.length = p := by simp [letters]
  have get (r : ℕ) (hr : r < letters.length) : word π (t + r) = letters[r] := by simp [letters]
  by_cases occurs : ThreeLabel.a ∈ letters
  · let j := 2 * countThree .b letters
    have whole := partialSum_add_eq_take threeWeight (word π) j t letters get
      letters.length le_rfl
    rw [List.take_length, len, listWeight_threeWeight] at whole
    have ha : (1 : ℤ) ≤ (countThree .a letters : ℤ) := by exact_mod_cast count_pos occurs
    have hj : ((j + 1 : ℕ) : ℤ) = 2 * (countThree .b letters : ℤ) + 1 := by simp [j]
    have sq := mul_le_mul_of_nonneg_left ha (sq_nonneg ((j + 1 : ℕ) : ℤ))
    rw [mul_one] at sq
    rw [hj] at whole sq
    exact ⟨j, by nlinarith [Int.natCast_nonneg (countThree .c letters)]⟩
  · let S := partialSum threeWeight (word π) 0
    have tally (r : ℕ) (hr : r ≤ p) :
        4 * (S (t + r) - S t) = r + potential (π.v (t + r)) - potential (π.v t) := by
      induction r with
      | zero => simp
      | succ r ih =>
        have prev := ih (by omega)
        have quiet : (π.e (t + r) : Edge).label ≠ .a := by
          intro he
          apply occurs
          have hr' : r < letters.length := by omega
          have mem := List.getElem_mem (l := letters) hr'
          rwa [← get r hr', show word π (t + r) = .a from he] at mem
        have step := potential_step _ quiet
        change 4 * threeWeight 0 (word π (t + r)) =
          1 + potential (arena.tgt (π.e (t + r))) - potential (arena.src (π.e (t + r))) at step
        rw [π.htgt, π.hsrc, Nat.add_assoc t r 1] at step
        change 4 * (S (t + r) + threeWeight 0 (word π (t + r)) - S t) = _
        push_cast
        linarith
    have hv : π.v (t + p) = π.v t := by rw [← π.hsrc, back, π.hsrc]
    have h := tally p le_rfl
    rw [hv] at h
    exact ⟨0, by change S t < S (t + p); omega⟩

/-- Every ultimately periodic play in the arena belongs to the original objective. -/
theorem periodic_wins (π : Play) {t p : ℕ} (hp : 0 < p)
    (period : ∀ n ≥ t, π.e (n + p) = π.e n) : WExists threeWeight (word π) := by
  obtain ⟨j, gain⟩ := period_gain π hp (period t le_rfl)
  let S := partialSum threeWeight (word π) j
  let drift := S (t + p) - S t
  have pos : (1 : ℤ) ≤ drift := by dsimp [drift, S]; omega
  have shift (r : ℕ) : S (t + r + p) = S (t + r) + drift := by
    induction r with
    | zero => simp [drift]
    | succ r ih =>
      rw [show t + (r + 1) + p = (t + r + p) + 1 by omega]
      change S (t + r + p) + threeWeight j (word π (t + r + p)) =
        S (t + r) + threeWeight j (word π (t + r)) + drift
      have same := congrArg Edge.label (period (t + r) (by omega))
      change word π (t + r + p) = word π (t + r) at same
      rw [same, ih]; omega
  have grows (r q : ℕ) : S (t + r) + q ≤ S (t + (r + q * p)) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, show t + (r + (q * p + p)) = t + (r + q * p) + p by omega,
        shift (r + q * p)]
      push_cast
      omega
  let cost := (Finset.range p).sup fun r => (S (t + r)).natAbs
  refine ⟨j, fun B => ⟨t + (B + cost) * p, fun n hn => ?_⟩⟩
  let q := (n - t) / p
  let r := (n - t) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hq : B + cost ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have split_n : t + (r + q * p) = n := by
    have eqn := Nat.div_add_mod (n - t) p
    rw [Nat.mul_comm] at eqn
    change q * p + r = n - t at eqn
    omega
  have bound : (S (t + r)).natAbs ≤ cost := Finset.le_sup (f := fun k => (S (t + k)).natAbs)
    (Finset.mem_range.mpr hr)
  have step := grows r q
  rw [split_n] at step
  change (B : ℤ) ≤ S n
  omega

/-- A deterministic controller may update its memory on every edge, including
the forced edges between returns to the hub. -/
structure Controller (Q : Type*) where
  init : Q
  move : (v : Vertex) → Q → {e : Edge // e.src = v}
  update : Q → Edge → Q

namespace Controller

variable {Q : Type*} (σ : Controller Q)

def step (x : Vertex × Q) : Vertex × Q :=
  let e := (σ.move x.1 x.2).val
  (e.tgt, σ.update x.2 e)

def state (σ : Controller Q) : ℕ → Vertex × Q
  | 0 => (.hub, σ.init)
  | n + 1 => step σ (state σ n)

def play : Play where
  v n := (state σ n).1
  e n := (σ.move (state σ n).1 (state σ n).2).val
  hsrc n := (σ.move (state σ n).1 (state σ n).2).property
  htgt _ := rfl

theorem finite_wins [Finite Q] : WExists threeWeight (word σ.play) := by
  obtain ⟨k, ⟨equiv⟩⟩ := Finite.exists_equiv_fin (Vertex × Q)
  obtain ⟨t, u, hlt, same⟩ := nat_pigeonhole_fin k fun n => equiv (state σ n)
  have sameTail (r : ℕ) : state σ (u + r) = state σ (t + r) := by
    induction r with
    | zero => exact equiv.injective same.symm
    | succ r ih => exact congrArg (step σ) ih
  apply periodic_wins σ.play (t := t) (p := u - t) (by omega)
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have eqn : t + r + (u - t) = u + r := by omega
  have states : state σ (t + r + (u - t)) = state σ (t + r) := eqn ▸ sameTail r
  exact congrArg (fun x : Vertex × Q => (σ.move x.1 x.2).val) states

end Controller

/-- Adam can win from the hub, but every deterministic finite controller loses. -/
theorem infinite_memory :
    (∃ π : Play, π.v 0 = Vertex.hub ∧ ¬ WExists threeWeight (word π)) ∧
    (∀ (Q : Type*) [Finite Q] (σ : Controller Q), WExists threeWeight (word σ.play)) := by
  refine ⟨⟨blockPlay pickBlock, ?_, losing_play⟩, fun _ _ σ => σ.finite_wins⟩
  change (blockEdge (pickBlock 0) 0).src = _
  cases pickBlock 0 <;> rfl

end PositionalUnions.ThreeLetterMemory
