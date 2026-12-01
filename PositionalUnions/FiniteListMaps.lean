module

public import PositionalUnions.FiniteLists

/-!
# Marked Graph Maps into Ordered Certificates (Appendix A)

At positive arity, a weak edge can decrease the tag or preserve a tag absent
from its marks. Pairing certificate states with their tags makes tag decreases
strict before the slice certificates are placed in a list.
-/

@[expose] public section

universe u z v

namespace PositionalUnions.FiniteList

variable {C : Type v} {w : ℕ → C → ℤ} {k : ℕ}

def Admits (P : Certificate w) (a : C) (x y : P.X) (r s : ℕ) (marks : Fin k → Prop) :=
  P.strict a x y ∨ P.weak a x y ∧ ∃ j : Fin k, r = j.val ∧ (s < r ∨ s = j.val ∧ ¬ marks j)

structure Mapping (w : ℕ → C → ℤ) {k : ℕ} (G : MarkedGraph.{u, z, v} C k) where
  cert : Certificate.{v, u + 1} w
  val : G.V → cert.X
  tag : G.V → ℕ
  edge : ∀ e, Admits cert (G.lbl e) (val (G.src e)) (val (G.tgt e))
    (tag (G.src e)) (tag (G.tgt e)) (G.mark e)

namespace Mapping

variable {G H : MarkedGraph.{u, z, v} C k}

def taggedValue (m : Mapping w G) (x : G.V) : m.cert.tagged.X := (m.val x, m.tag x)

theorem taggedEdge (m : Mapping w G) (e : G.E) :
    m.cert.tagged.strict (G.lbl e) (m.taggedValue (G.src e)) (m.taggedValue (G.tgt e)) ∨
    m.cert.tagged.weak (G.lbl e) (m.taggedValue (G.src e)) (m.taggedValue (G.tgt e)) ∧
    ∃ j : Fin k, m.tag (G.src e) = j.val ∧ m.tag (G.tgt e) = j.val ∧ ¬ G.mark e j := by
  rcases m.edge e with hs | ⟨hw, j, hs, ht | ⟨ht, absent⟩⟩
  · exact Or.inl (Or.inl hs)
  · exact Or.inl (Or.inr ⟨hw, ht⟩)
  · exact Or.inr ⟨Or.inr ⟨hw, le_of_eq (ht.trans hs.symm)⟩, j, hs, ht, absent⟩

def pull (m : Mapping w H) (f : G.V → H.V) (g : G.E → H.E)
    (hs : ∀ e, H.src (g e) = f (G.src e)) (ht : ∀ e, H.tgt (g e) = f (G.tgt e))
    (hl : ∀ e, H.lbl (g e) = G.lbl e) (hm : ∀ e, H.mark (g e) = G.mark e) :
    Mapping w G where
  cert := m.cert
  val v := m.val (f v)
  tag v := m.tag (f v)
  edge e := by simpa only [hs, ht, hl, hm] using m.edge (g e)

/-- Assemble maps on possibly overlapping regions. The selected index may
decrease along an edge, in which case the ordered sum gives strict progress. -/
noncomputable def cover {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (R : ι → G.V → Prop) (m : ∀ i, Mapping w (G.inducedSubgraph (R i)))
    (idx : G.V → ι) (mem : ∀ v, R (idx v) v) (dec : ∀ e, idx (G.tgt e) ≤ idx (G.src e)) :
    Mapping w G where
  cert := Certificate.orderedSum fun i => (m i).cert
  val v := ⟨idx v, (m (idx v)).val ⟨v, mem v⟩⟩
  tag v := (m (idx v)).tag ⟨v, mem v⟩
  edge e := by
    rcases lt_or_eq_of_le (dec e) with h | h
    · exact Or.inl (.left _ _ h)
    · let i := idx (G.src e)
      have hs : idx (G.src e) = i := rfl
      have ht := h.trans hs
      have ms : R i (G.src e) := hs ▸ mem _
      have mt : R i (G.tgt e) := ht ▸ mem _
      have transfer (i : ι) (v : G.V) (hv : idx v = i) (hm : R i v) :
          (⟨idx v, (m (idx v)).val ⟨v, mem v⟩⟩ :
            (Certificate.orderedSum fun j => (m j).cert).X) =
              ⟨i, (m i).val ⟨v, hm⟩⟩ ∧
          (m (idx v)).tag ⟨v, mem v⟩ = (m i).tag ⟨v, hm⟩ := by
        subst i
        exact ⟨rfl, rfl⟩
      obtain ⟨et, tt⟩ := transfer i _ ht mt
      rw [et, tt]
      rcases (m i).edge ⟨e, ms, mt⟩ with step | ⟨step, j, hj⟩
      · exact Or.inl (.right _ _ step)
      · exact Or.inr ⟨.right _ _ step, j, hj⟩

noncomputable def goodPart (G : MarkedGraph.{u, z, v} C k) :
    Mapping w (G.inducedSubgraph fun v => Nonempty (Mapping w (G.cone v))) := by
  classical
  let I := {v : G.V // Nonempty (Mapping w (G.cone v))}
  letI : LinearOrder I := linearOrderOfSTO WellOrderingRel
  letI : WellFoundedLT I := IsWellOrder.wf (r := WellOrderingRel)
  let H := G.inducedSubgraph (fun v => Nonempty (Mapping w (G.cone v)))
  let R (i : I) (x : H.V) := G.toLabeledGraph.Reachable i.val x.val
  have hn (x : H.V) : ({i : I | R i x}).Nonempty :=
    ⟨x, LabeledGraph.Reachable.refl _ _⟩
  let idx (x : H.V) := wellFounded_lt.min _ (hn x)
  have mem (x : H.V) : R (idx x) x := wellFounded_lt.min_mem _ (hn x)
  apply cover R _ idx mem
  · intro e
    apply le_of_not_gt
    exact wellFounded_lt.not_lt_min {i : I | R i (H.tgt e)} (show R (idx (H.src e)) (H.tgt e) from
      (mem (H.src e)).trans (LabeledGraph.Reachable.of_edge e.val))
  · intro i
    exact (Classical.choice i.property).pull
      (fun x => ⟨x.val.val, x.property⟩)
      (fun e => ⟨e.val.val, e.property.1, e.property.2⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

noncomputable def twoParts (G : MarkedGraph.{u, z, v} C k) (P : G.V → Prop)
    (closed : ∀ e, P (G.src e) → P (G.tgt e))
    (hi : Mapping w (G.inducedSubgraph fun v => ¬ P v))
    (lo : Mapping w (G.inducedSubgraph P)) : Mapping w G := by
  classical
  let R : ULift.{u} Bool → G.V → Prop := fun b => if b.down then (fun v => ¬ P v) else P
  let idx (v : G.V) : ULift.{u} Bool := ⟨decide (¬ P v)⟩
  apply cover R _ idx
  · intro x
    by_cases hx : P x <;> simp [R, idx, hx]
  · intro e
    by_cases hs : P (G.src e)
    · simp [idx, hs, closed e hs]
    · by_cases ht : P (G.tgt e) <;> simp [idx, hs, ht]
  · rintro ⟨b⟩
    cases b
    exacts [lo, hi]

/-- The cone and marker operations needed by the common fair diagonal. -/
noncomputable def family (w : ℕ → C → ℤ) : MarkedMaps.{u, z, v} C where
  Maps G := Nonempty (Mapping w G)
  ofHom f g hs ht hl hm := fun ⟨m⟩ => ⟨m.pull f g hs ht hl hm⟩
  goodPart G := ⟨goodPart G⟩
  twoParts G P closed := fun ⟨hi⟩ ⟨lo⟩ => ⟨twoParts G P closed hi lo⟩
  emptyEdges _ he := ⟨{
    cert := Certificate.trivial w
    val := fun _ => PUnit.unit
    tag := fun _ => 0
    edge := fun e => (he e).elim }⟩
  missing _ r hm := ⟨{
    cert := Certificate.trivial w
    val := fun _ => PUnit.unit
    tag := fun _ => r.val
    edge := fun e => Or.inr ⟨True.intro, r, rfl, Or.inr ⟨rfl, hm e⟩⟩ }⟩

end Mapping
end PositionalUnions.FiniteList
