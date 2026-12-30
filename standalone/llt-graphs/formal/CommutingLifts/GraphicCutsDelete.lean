module
public import CommutingLifts.GraphicCutsMetric

/-!
# Deleting a label preserves the connectivity of all tight clusters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

variable {V : Type*} {B L : Square (Option V)} {a k : ℕ}

/-- At a fixed level it suffices to orient edges at none outwards. -/
theorem linked_step (h : Tree B) (hl : Sym L) (hc : Linked B L)
    {s : ℕ} (hs : 0 < s) (f : V → Prop) (c : Prop)
    (old : ∀ i j, s ≤ rest B i j → distance (rest B) i j = rest L i j → (f i ↔ f j))
    (new : ∀ i, s ≤ B none (some i) → distance B none (some i) = L none (some i) → (c ↔ f i)) :
    ∀ i j : Option V, s ≤ B i j → (i.elim c f ↔ j.elim c f) := by
  apply hc s hs
  rintro (_|i) (_|j) hij he
  · exact Iff.rfl
  · exact new j hij he
  · rw [h.symm] at hij
    rw [h.swap, hl (some i) none] at he
    exact (new i hij he).symm
  · exact old i j hij he

/-- An actual edge to a deepest neighbour is required by normality. -/
theorem Top.tight (h : Top B a k) (n : Normal B L) (hl : Sym L) (ha : 0 < a) :
    ∃ p, B none (some p) = a ∧ distance B none (some p) = L none (some p) := by
  obtain ⟨q, hq⟩ := h.witness
  by_contra hn
  have e := linked_step n.toTree hl n.linked ha (fun _ => False) True
    (fun _ _ _ _ => Iff.rfl)
    (fun i hi he => (hn ⟨i, le_antisymm (h.upper i) hi, he⟩).elim)
    none (some q) hq.ge
  exact e.mp trivial

theorem Top.join (h : Top B a k) (t : Tree B) (b : Fits B L)
    {p q : V} (hp : B none (some p) = a)
    (ep : distance B none (some p) = L none (some p))
    (eq : distance B none (some q) = L none (some q))
    (hq : B none (some q) = rest B p q) :
    distance (rest B) p q = project L k p q := by
  apply le_antisymm (h.fits t b p q)
  apply le_trans (min_le_right _ _)
  have := h.height
  have := t.add none (some p)
  have := t.add none (some q)
  have hz := t.rest.add p q
  simp only [rest] at hz hq
  omega

theorem Top.retain (h : Top B a k) (n : Normal B L) {i j : V}
    (he : distance (rest B) i j = rest L i j) :
    distance (rest B) i j = project L k i j := by
  apply le_antisymm (h.fits n.toTree n.fits i j)
  exact (min_le_left _ _).trans_eq he.symm

/-- Above the attachment point, the erased label is isolated. -/
theorem Top.higher (h : Top B a k) (n : Normal B L) (hl : Sym L)
    {s : ℕ} (f : V → Prop) (hs : s ≤ a)
    (hf : ∀ i j, s ≤ rest B i j → distance (rest B) i j = project L k i j → (f i ↔ f j))
    (p q : V) (hpq : a < rest B p q) : f p ↔ f q := by
  refine linked_step n.toTree hl n.linked (Nat.succ_pos a) f False ?_ ?_ (some p) (some q) hpq
  · intro i j hij he
    exact hf i j (by omega) (h.retain n he)
  · intro i hi
    have := h.upper i
    omega

/-- A two-colouring of the projected tight graph extends across the
removed vertex at the same level. -/
theorem Top.delete (h : Top B a k) (n : Normal B L) (hl : Sym L) :
    Normal (rest B) (project L k) := by
  refine ⟨n.toTree.rest, h.fits n.toTree n.fits, ?_⟩
  intro s hs f hf
  have old : ∀ i j, s ≤ rest B i j → distance (rest B) i j = rest L i j → (f i ↔ f j) :=
    fun i j h' e => hf i j h' (h.retain n e)
  intro i j hij
  by_cases ha : s ≤ a
  · obtain ⟨p, hp, ep⟩ := h.tight n hl (hs.trans_le ha)
    refine linked_step n.toTree hl n.linked hs f (f p) old ?_ (some i) (some j) hij
    intro q hq eq
    have hm : B none (some q) = min a (rest B p q) := by
      rw [← hp]
      exact n.toTree.mixed none _ _ ((h.upper q).trans_eq hp.symm)
    by_cases hh : a < rest B p q
    · exact h.higher n hl f ha hf p q hh
    · rw [min_eq_right (le_of_not_gt hh)] at hm
      exact hf p q (hq.trans_eq hm) (h.join n.toTree n.fits hp ep eq hm)
  · refine linked_step n.toTree hl n.linked hs f False old ?_ (some i) (some j) hij
    intro q hq
    exact (ha (hq.trans (h.upper q))).elim

theorem Top.low (h : Top B a k) (t : Tree B) (b : Fits B L) (i : V) :
    rest B i i + k - L none (some i) ≤ a := by
  have := h.height
  have := h.upper i
  have := t.add none (some i)
  have := b none (some i)
  unfold rest
  omega

/-- There is a label p that determines every entry at the erased vertex.
Its choice depends only on the projected matrix, the capacities and k. -/
theorem Top.recover (h : Top B a k) (n : Normal B L) (hl : Sym L) :
    ∃ p, rest B p p + k - L none (some p) = a ∧ B none (some p) = a := by
  by_cases ha : 0 < a
  · obtain ⟨p,hp,ep⟩ := h.tight n hl ha
    refine ⟨p, ?_, hp⟩
    have := h.height
    have := n.toTree.add none (some p)
    unfold rest
    omega
  · obtain ⟨p,hp⟩ := h.witness
    exact ⟨p, le_antisymm (h.low n.toTree n.fits p) (by omega), hp⟩

theorem Top.reach (h : Top B a k) (t : Tree B) (b : Fits B L) {p : V}
    (hp : rest B p p + k - L none (some p) = a) :
    B none (some p) = a := by
  have := h.height
  have := h.upper p
  have := t.add none (some p)
  have := b none (some p)
  unfold rest at hp
  omega

/-- A normal monomial has at most one normal lift with prescribed new exponent. -/
theorem Top.unique {C : Square (Option V)} {a' : ℕ}
    (h : Top B a k) (g : Top C a' k) (n : Normal B L) (m : Normal C L)
    (hl : Sym L) (e : rest B = rest C) : B = C := by
  obtain ⟨p, hp, ep⟩ := h.recover n hl
  obtain ⟨q, hq, _⟩ := g.recover m hl
  have e₁ := h.low n.toTree n.fits q
  have e₂ := g.low m.toTree m.fits p
  rw [e, hq] at e₁
  rw [e] at hp
  rw [hp] at e₂
  have ea := le_antisymm e₂ e₁
  rw [← ea] at g
  have ep' := g.reach m.toTree m.fits hp
  have row (i : V) : B none (some i) = C none (some i) := by
    rw [n.toTree.mixed none (some p) (some i) ((h.upper i).trans_eq ep.symm),
        m.toTree.mixed none (some p) (some i) ((g.upper i).trans_eq ep'.symm), ep, ep']
    exact congrArg (min a) (congrFun (congrFun e p) i)
  funext i j
  cases i <;> cases j
  · exact h.height.trans g.height.symm
  · exact row _
  · rw [n.symm, m.symm]
    exact row _
  · exact congrFun (congrFun e _) _

end GraphicCuts

end
end CommutingLifts
