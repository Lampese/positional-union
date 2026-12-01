module

public import PositionalUnions.Arenas

/-!
# Separated Restarts, Two-Choice Projection, and One-Player Chains (Section 4)

Transfer lemmas from Section 4:
* Lemma 4.3 (`separated_restart_sound`): soundness of a restarted play with no two
  consecutive restart steps.
* Lemma 4.4 (`project_two_choices`): projecting a positional strategy on the bipartite
  double cover back to at most two candidate moves per Eve vertex.
* Lemma 4.6 (`fix_losing_loops`) and `forwardTest_of_components`: eliminating at most
  one losing self-loop per Eve vertex via the one-player chain test, and verifying the
  chain test for countable unions of positional prefix-independent components.
-/

@[expose] public section

namespace PositionalUnions.BlockReturn

universe u e v w f

variable {C : Type v}

/-- The word (or edge list) on `[s, s + k)`. -/
def segment {α : Type*} (word : ℕ → α) (s : ℕ) : ℕ → List α
  | 0 => []
  | k + 1 => word s :: segment word (s + 1) k

private theorem segmentLength {α : Type*} (word : ℕ → α) (s k : ℕ) :
    (segment word s k).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [segment, ih]

private theorem mapSegment {α β : Type*} (g : α → β) (word : ℕ → α) (s k : ℕ) :
    (segment word s k).map g = segment (fun n => g (word n)) s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [segment, ih]

private theorem prependEdge {G : LabeledGraph.{u, e, v} C} {x y : G.V} (a : G.E)
    (h : G.tgt a = x) (p : G.Path x y) : ∃ q : G.Path (G.src a) y, q.edges = a :: p.edges := by
  subst x
  exact ⟨.cons a rfl p, rfl⟩

/-- All moves between consecutive restarts belong to one genuine forest path. -/
private theorem traceInterval {G : LabeledGraph.{u, e, v} C} (move : ℕ → G.E) (mark : ℕ → Prop)
    (join : ∀ n, ¬ mark (n + 1) → G.tgt (move n) = G.src (move (n + 1)))
    (s k : ℕ) (clear : ∀ r, s < r → r ≤ s + k → ¬ mark r) :
    ∃ p : G.Path (G.src (move s)) (G.tgt (move (s + k))), p.edges = segment move s (k + 1) := by
  induction k generalizing s with
  | zero => exact ⟨.cons (move s) rfl (.nil _), rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (s + 1) (fun r hr hb => clear r (by omega) (by omega))
    obtain ⟨q, hq⟩ := prependEdge (move s) (join s (clear _ (by omega) (by omega))) p
    rw [show s + (k + 1) = s + 1 + k by omega]
    exact ⟨q, by rw [hq, hp]; rfl⟩

private theorem restorePrefix {V : (ℕ → C) → Prop} (hpref : PrefixIndependent V)
    (word : ℕ → C) (s : ℕ) (tailWin : V fun n => word (s + n)) : V word := by
  have eq : prependWord ((List.range s).map word) (fun n => word (s + n)) = word := by
    funext n
    by_cases h : n < s
    · simp [prependWord, h]
    · simp [prependWord, h, show s + (n - s) = n by omega]
  exact eq ▸ (hpref _ _).mpr tailWin

/-- Lemma 4.3 (Fixing choices at separated vertices): soundness of a restarted play,
covering both finitely many restarts and infinitely many separated restarts. -/
theorem separated_restart_sound {G : LabeledGraph.{u, e, v} C} {P : Type*} [LE P]
    (V : (ℕ → C) → Prop) (hpref : PrefixIndependent V)
    (forest : ∀ p : G.InfinitePath, V (fun n => G.lbl (p.e n)))
    (rank : G.V → P) (R : List C → P → P → Prop)
    (down : ∀ d x y z, R d x y → z ≤ y → R d x z)
    (mapBlock : ∀ {x y} (p : G.Path x y), 2 ≤ p.length → R (p.edges.map G.lbl) (rank x) (rank y))
    (sound : ∀ (word : ℕ → C) (t : ℕ → ℕ) (r : ℕ → P), (∀ j, t j + 2 ≤ t (j + 1)) →
      (∀ j, R (segment word (t j) (t (j + 1) - t j)) (r j) (r (j + 1))) →
      V (fun n => word (t 0 + n)))
    (move : ℕ → G.E) (mark : ℕ → Prop) (apart : ∀ n, mark n → ¬ mark (n + 1))
    (join : ∀ n, ¬ mark (n + 1) → G.tgt (move n) = G.src (move (n + 1)))
    (reset : ∀ n, mark (n + 1) → rank (G.src (move (n + 1))) ≤ rank (G.tgt (move n))) :
    V (fun n => G.lbl (move n)) := by
  classical
  let word (n : ℕ) := G.lbl (move n)
  by_cases often : ∀ n : ℕ, ∃ t, n < t ∧ mark t
  · let hit (s : ℕ) := @Nat.findX (fun r => s < r ∧ mark r)
      (fun _ => Classical.propDecidable _) (often s)
    let next (s : ℕ) := (hit s).val
    have later (s : ℕ) : s < next s := (hit s).property.1.1
    have marks (s : ℕ) : mark (next s) := (hit s).property.1.2
    let t : ℕ → ℕ := Nat.rec (next 0) (fun _ s => next s)
    have step (j : ℕ) : t (j + 1) = next (t j) := rfl
    have visit (j : ℕ) : mark (t j) := by cases j <;> apply marks
    have gap (j : ℕ) : t j + 2 ≤ t (j + 1) := by
      have h := later (t j)
      have hn := apart (t j) (visit j)
      have different : t (j + 1) ≠ t j + 1 := fun eq => hn (eq ▸ visit (j + 1))
      rw [step] at different ⊢
      omega
    apply restorePrefix hpref word (t 0)
    apply sound word t (fun j => rank (G.src (move (t j)))) gap
    intro j
    let k := t (j + 1) - t j - 1
    have distance := gap j
    have endTime : t j + k + 1 = t (j + 1) := by dsimp [k]; omega
    have clear (r : ℕ) (h₁ : t j < r) (h₂ : r ≤ t j + k) : ¬ mark r := by
      have hl : r < next (t j) := by rw [← step]; omega
      exact fun hr => (hit (t j)).property.2 r hl ⟨h₁, hr⟩
    obtain ⟨p, hp⟩ := traceInterval move mark join (t j) k clear
    have length : p.length = k + 1 := by
      rw [← LabeledGraph.Path.length_edges, hp, segmentLength]
    have actual := mapBlock p (by omega)
    rw [hp, mapSegment] at actual
    have small := reset (t j + k) (endTime.symm ▸ visit (j + 1))
    rw [endTime] at small
    rw [show t (j + 1) - t j = k + 1 by omega]
    exact down _ _ _ _ actual small
  · obtain ⟨s, last⟩ := Classical.not_forall.mp often
    have noMark (n : ℕ) : ¬ mark (s + n + 1) := fun h => last ⟨_, by omega, h⟩
    let p : G.InfinitePath := ⟨fun n => G.src (move (s + n)), fun n => move (s + n),
      fun _ => rfl, fun n => join _ (noMark n)⟩
    exact restorePrefix hpref word s (forest p)

private def historyLength {A : Arena.{u, e, v} C} {s : A.V} :
    ∀ {x}, History A s x → ℕ
  | _, .start => 0
  | _, .snoc h _ _ => historyLength h + 1

private theorem length_cast {A : Arena.{u, e, v} C} {s x y : A.V} (h : History A s x)
    (p : x = y) : historyLength (p ▸ h : History A s y) = historyLength h := by
  cases p
  rfl

private theorem play_length {A : Arena.{u, e, v} C} (π : A.toLabeledGraph.InfinitePath) (n : ℕ) :
    historyLength (playHistory π n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [playHistory, length_cast, historyLength, ih]

/-- Bipartite double cover of `A`: the bit stored on an edge is its departure bit. -/
@[reducible] def parityArena (A : Arena.{u, e, v} C) : Arena.{u, e, v} C where
  V := A.V × Bool
  E := A.E × Bool
  src d := (A.src d.1, d.2)
  tgt d := (A.tgt d.1, !d.2)
  lbl d := A.lbl d.1
  isEve x := A.isEve x.1
  no_sink := fun ⟨x, b⟩ => by
    obtain ⟨d, h⟩ := A.no_sink x
    exact ⟨(d, b), Prod.ext h rfl⟩

private def phase : ℕ → Bool
  | 0 => false
  | n + 1 => !(phase n)

/-- Lemma 4.4 (Two choices per vertex): projecting a positional strategy on `parityArena A`
keeps at most two candidate moves at each Eve vertex and wins on the entire winning region. -/
theorem project_two_choices {A : Arena.{u, e, v} C} (V : (ℕ → C) → Prop)
    (τ : PositionalStrategy (parityArena A))
    (won : ∀ x, WinsFrom A V x → StrategyWinsFrom (parityArena A) V τ.toStrategy (x, false)) :
    ∃ σ : Strategy A, (∀ x, WinsFrom A V x → StrategyWinsFrom A V σ x) ∧
      ∀ x (he : A.isEve x) {s} (h : History A s x),
        (σ.move h he).val = (τ (x, false) he).val.1 ∨
        (σ.move h he).val = (τ (x, true) he).val.1 := by
  let σ : Strategy A := ⟨fun {_ x} h he =>
    let choice := τ (x, phase (historyLength h)) he
    ⟨choice.val.1, congrArg Prod.fst choice.property⟩⟩
  refine ⟨σ, ?_, ?_⟩
  · intro x win π start consistent
    let ρ : (parityArena A).toLabeledGraph.InfinitePath :=
      ⟨fun n => (π.v n, phase n), fun n => (π.e n, phase n),
       fun n => Prod.ext (π.hsrc n) rfl, fun n => Prod.ext (π.htgt n) rfl⟩
    apply won x win ρ (Prod.ext start rfl)
    intro n he
    apply Prod.ext
    · change π.e n = (τ (π.v n, phase n) he).val.1
      exact (consistent n he).trans
        (congrArg (fun k => (τ (π.v n, phase k) he).val.1) (play_length π n))
    · exact (congrArg Prod.snd (τ (π.v n, phase n) he).property).symm
  · intro x he s h
    cases hb : phase (historyLength h) with
    | false => exact Or.inl (congrArg (fun b => (τ (x, b) he).val.1) hb)
    | true => exact Or.inr (congrArg (fun b => (τ (x, b) he).val.1) hb)

/-- Eve can replay any chosen path on an all-Eve arena. -/
theorem wins_of_path {B : Arena.{w, f, v} C} (allEve : ∀ x, B.isEve x)
    (V : (ℕ → C) → Prop) (π : B.toLabeledGraph.InfinitePath)
    (accepted : V fun n => B.lbl (π.e n)) : WinsFrom B V (π.v 0) := by
  classical
  let σ : Strategy B := ⟨fun {_ x} h _ =>
    if hs : B.src (π.e (historyLength h)) = x then ⟨_, hs⟩
    else ⟨_, (B.no_sink x).choose_spec⟩⟩
  refine ⟨σ, ?_⟩
  intro ρ start consistent
  have move (n : ℕ) (hv : ρ.v n = π.v n) : ρ.e n = π.e n := by
    have hc := consistent n (allEve _)
    have hs : B.src (π.e n) = ρ.v n := (π.hsrc n).trans hv.symm
    simpa [σ, play_length, hs] using hc
  have vertex (n : ℕ) : ρ.v n = π.v n := by
    induction n with
    | zero => exact start
    | succ n ih => rw [← ρ.htgt n, move n ih, π.htgt n]
  simpa only [funext (fun n => move n (vertex n))] using accepted

/-- A map of arenas that lifts every Eve move admits a winning path above any winning
strategy in the base arena. -/
theorem exists_winning_path_above {A : Arena.{u, e, v} C} (B : Arena.{w, f, v} C)
    (vertex : B.V → A.V) (edge : B.E → A.E)
    (source : ∀ d, A.src (edge d) = vertex (B.src d))
    (target : ∀ d, A.tgt (edge d) = vertex (B.tgt d))
    (label : ∀ d, A.lbl (edge d) = B.lbl d)
    (liftEve : ∀ z, A.isEve (vertex z) → ∀ a, A.src a = vertex z →
      ∃ d, B.src d = z ∧ edge d = a)
    (V : (ℕ → C) → Prop) (z₀ : B.V) (win : WinsFrom A V (vertex z₀)) :
    ∃ ρ : B.toLabeledGraph.InfinitePath, ρ.v 0 = z₀ ∧ V (fun n => B.lbl (ρ.e n)) := by
  classical
  obtain ⟨σ, hσ⟩ := win
  let State := Σ z : B.V, History A (vertex z₀) (vertex z)
  have available (s : State) : ∃ d, B.src d = s.1 ∧
      ∀ he : A.isEve (vertex s.1), edge d = (σ.move s.2 he).val := by
    by_cases he : A.isEve (vertex s.1)
    · obtain ⟨d, hs, hd⟩ := liftEve s.1 he _ (σ.move s.2 he).property
      exact ⟨d, hs, fun _ => hd⟩
    · exact ⟨_, (B.no_sink s.1).choose_spec, fun h => (he h).elim⟩
  let pick (s : State) := (available s).choose
  have atSource (s : State) : B.src (pick s) = s.1 := (available s).choose_spec.1
  let next (s : State) : State := ⟨B.tgt (pick s), target (pick s) ▸
    History.snoc s.2 (edge (pick s)) ((source _).trans (congrArg vertex (atSource s)))⟩
  let run : ℕ → State := Nat.rec ⟨z₀, .start⟩ (fun _ s => next s)
  let ρ : B.toLabeledGraph.InfinitePath :=
    ⟨fun n => (run n).1, fun n => pick (run n), fun n => atSource (run n), fun _ => rfl⟩
  let π : A.toLabeledGraph.InfinitePath :=
    ⟨fun n => vertex (ρ.v n), fun n => edge (ρ.e n),
     fun n => (source _).trans (congrArg vertex (ρ.hsrc n)), fun n => target _⟩
  have histories (n : ℕ) : playHistory π n = (run n).2 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [playHistory, ih]; rfl
  have consistent : PlayConsistent A σ π := by
    intro n he
    change edge (pick (run n)) = (σ.move (playHistory π n) he).val
    rw [histories]
    exact (available (run n)).choose_spec.2 he
  refine ⟨ρ, rfl, ?_⟩
  simpa only [π, label] using hσ π rfl consistent

/-- One-player chain arena with a forward edge at each level and an optional family of loops. -/
@[reducible] def chain (a : ℕ → C) {K : ℕ → Type f} (b : (n : ℕ) → K n → C) :
    Arena.{0, f, v} C where
  V := ℕ
  E := ℕ ⊕ (Σ n, K n)
  src := Sum.elim id Sigma.fst
  tgt := Sum.elim Nat.succ Sigma.fst
  lbl := Sum.elim a (fun p => b p.1 p.2)
  isEve := fun _ => True
  no_sink := fun n => ⟨.inl n, rfl⟩

private def forward (a : ℕ → C) {K : ℕ → Type f} (b : (n : ℕ) → K n → C) :
    (chain a b).toLabeledGraph.InfinitePath :=
  ⟨id, Sum.inl, fun _ => rfl, fun _ => rfl⟩

private def stall (a : ℕ → C) {K : ℕ → Type f} (b : (n : ℕ) → K n → C)
    (s : ℕ) (j : K s) : (chain a b).toLabeledGraph.InfinitePath where
  v t := min t s
  e t := if t < s then .inl t else .inr ⟨s, j⟩
  hsrc t := by by_cases h : t < s <;> simp [chain, h] <;> omega
  htgt t := by
    by_cases h : t < s <;> simp [chain, h] <;> omega

/-- Any winning positional choice on the chain must advance at every level. -/
theorem forced_forward (V : (ℕ → C) → Prop) (hpref : PrefixIndependent V)
    (a : ℕ → C) {K : ℕ → Type f} (b : (n : ℕ) → K n → C)
    (bad : ∀ n j, ¬ V (fun _ => b n j)) (τ : PositionalStrategy (chain a b))
    (won : StrategyWinsFrom (chain a b) V τ.toStrategy 0) : V a := by
  classical
  have advance (n : ℕ) : (τ n trivial).val = .inl n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      generalize heq : (τ n trivial).val = d
      have hs := (τ n trivial).property
      rw [heq] at hs
      cases d with
      | inl m => exact congrArg Sum.inl (show m = n from hs)
      | inr p =>
        obtain ⟨m, j⟩ := p
        change m = n at hs
        subst m
        exfalso
        have follows : PlayConsistent (chain a b) τ.toStrategy (stall a b n j) := by
          intro t _
          change (if t < n then Sum.inl t else Sum.inr ⟨n, j⟩) = (τ (min t n) trivial).val
          by_cases h : t < n
          · rw [ite_eq_left h, Nat.min_eq_left h.le, ih t h]
          · rw [ite_eq_right h, Nat.min_eq_right (Nat.le_of_not_gt h), heq]
        have ha := won (stall a b n j) (Nat.zero_min n) follows
        have spells : (fun t => (chain a b).lbl ((stall a b n j).e t)) =
            prependWord ((List.range n).map a) (fun _ => b n j) := by
          funext t
          by_cases h : t < n <;> simp [stall, chain, prependWord, h]
        rw [spells] at ha
        exact bad n j ((hpref _ _).mp ha)
  exact won (forward a b) rfl (fun n _ => (advance n).symm)

/-- The one-player chain hypothesis of Theorem 4.2. -/
def ForwardTest (V : (ℕ → C) → Prop) : Prop :=
  ∀ (a : ℕ → C) (K : ℕ → Type f) (b : (n : ℕ) → K n → C),
    (∀ n, Subsingleton (K n)) → (∀ n j, ¬ V (fun _ => b n j)) →
    (∃ ρ : (chain a b).toLabeledGraph.InfinitePath, ρ.v 0 = 0 ∧
       V (fun n => (chain a b).lbl (ρ.e n))) → V a

/-- A union satisfies the chain hypothesis whenever each component is prefix-independent
and positional on one-player chains. -/
theorem forwardTest_of_components {I : Type*} (W : I → (ℕ → C) → Prop)
    (hpref : ∀ i, PrefixIndependent (W i))
    (pos : ∀ i (a : ℕ → C) (K : ℕ → Type f) (b : (n : ℕ) → K n → C),
      (∀ n, Subsingleton (K n)) → UniformlyPositionalOn (chain a b) (W i)) :
    ForwardTest.{v, f} (fun word => ∃ i, W i word) := by
  intro a K b unique bad win
  obtain ⟨ρ, start, i, accepts⟩ := win
  have startWin := wins_of_path (fun _ => trivial) (W i) ρ accepts
  rw [start] at startWin
  obtain ⟨τ, hτ⟩ := pos i a K b unique
  exact ⟨i, forced_forward (W i) (hpref i) a b
    (fun n j acceptsLoop => bad n j ⟨i, acceptsLoop⟩) τ (hτ 0 startWin)⟩

/-- Lemma 4.6 (Testing one play at a time): if every alternative to `τ` at an Eve vertex
is a losing self-loop (and at most one such loop exists per vertex), then `τ` wins on the
entire winning region against arbitrary Adam. -/
theorem fix_losing_loops {A : Arena.{u, e, v} C} (V : (ℕ → C) → Prop)
    (test : ForwardTest.{v, e} V) (τ : PositionalStrategy A)
    (unique : ∀ x (he : A.isEve x), Subsingleton {d : A.E // A.src d = x ∧ d ≠ (τ x he).val})
    (loops : ∀ x (he : A.isEve x) d, A.src d = x → d ≠ (τ x he).val →
      A.tgt d = x ∧ ¬ V (fun _ => A.lbl d)) :
    ∀ x, WinsFrom A V x → StrategyWinsFrom A V τ.toStrategy x := by
  classical
  intro x win π start consistent
  let a (n : ℕ) := A.lbl (π.e n)
  let K (n : ℕ) := {d : A.E // A.isEve (π.v n) ∧ A.src d = π.v n ∧ d ≠ π.e n}
  let b (n : ℕ) (j : K n) := A.lbl j.val
  have different {n : ℕ} (j : K n) (he : A.isEve (π.v n)) : j.val ≠ (τ (π.v n) he).val :=
    fun eq => j.property.2.2 (eq.trans (consistent n he).symm)
  have loop {n : ℕ} (j : K n) := loops (π.v n) j.property.1 j.val j.property.2.1
    (different j j.property.1)
  apply test a K b
  · intro n
    refine ⟨fun j k => ?_⟩
    let he := j.property.1
    have eq := (unique (π.v n) he).allEq ⟨j.val, j.property.2.1, different j he⟩
      ⟨k.val, k.property.2.1, different k he⟩
    exact Subtype.ext
      (congrArg (fun d : {d : A.E // A.src d = π.v n ∧ d ≠ (τ _ he).val} => d.val) eq)
  · exact fun _ j => (loop j).2
  · let edge : (chain a b).E → A.E := Sum.elim π.e (fun p => p.2.val)
    apply exists_winning_path_above (chain a b) π.v edge _ _ _ _ V 0
    · simpa only [start] using win
    · rintro (n | ⟨n, j⟩)
      · exact π.hsrc n
      · exact j.property.2.1
    · rintro (n | ⟨n, j⟩)
      · exact π.htgt n
      · exact (loop j).1
    · rintro (n | ⟨n, j⟩) <;> rfl
    · intro n he d hd
      by_cases hm : d = π.e n
      · exact ⟨.inl n, rfl, hm.symm⟩
      · exact ⟨.inr ⟨n, ⟨d, he, hd, hm⟩⟩, rfl, rfl⟩

end PositionalUnions.BlockReturn
