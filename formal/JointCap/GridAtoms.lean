import JointCap.GridMeasure

/-! Removing the zero weights from a possibly sparse coupling. The new
family keeps the affine map and duration of its original stopped word. -/

noncomputable section

open MeasureTheory Real
open scoped Classical

namespace JointCap

variable {V C : Type*} {B : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a : Family V} {S : Finset B} {W : a.I → B → ℝ}

def positivePairs (a : Family V) (S : Finset B) (W : a.I → B → ℝ) :
    Finset (a.I × B) :=
  (Finset.univ ×ˢ S).filter (fun iz => 0 < W iz.1 iz.2)

def splitBlock (a : Family V) (S : Finset B) (W : a.I → B → ℝ) : Family V where
  I := ↥(positivePairs a S W)
  finite := inferInstance
  p := fun iz => W iz.val.1 iz.val.2
  duration := fun iz => a.duration iz.val.1
  U := fun iz => a.U iz.val.1
  b := fun iz => a.b iz.val.1

def pairLabel (a : Family V) (S : Finset B) (W : a.I → B → ℝ) (r : a.I → B → C)
    (iz : (splitBlock a S W).I) : C := r iz.val.1 iz.val.2

theorem splitBlock_pos (a : Family V) (S : Finset B) (W : a.I → B → ℝ)
    (iz : (splitBlock a S W).I) : 0 < (splitBlock a S W).p iz :=
  (Finset.mem_filter.mp iz.property).2

theorem positivePairs_sum (S : Finset B) (hW : ∀ i z, 0 ≤ W i z)
    (f : a.I × B → ℝ) (hf : ∀ i z, W i z = 0 → f (i, z) = 0) :
    ∑ iz : ↥(positivePairs a S W), f iz.val = ∑ i, ∑ z ∈ S, f (i, z) := by
  rw [Finset.univ_eq_attach, Finset.sum_attach, positivePairs]
  rw [Finset.sum_filter_of_ne]
  · exact Finset.sum_product _ _ _
  · rintro ⟨i, z⟩ _ hne
    exact (hW i z).lt_of_ne fun he => hne (hf i z he.symm)

theorem splitBlock_total (hW : ∀ i z, 0 ≤ W i z) (hrow : ∀ i, ∑ z ∈ S, W i z = a.p i)
    (htotal : ∑ i, a.p i = 1) :
    ∑ iz, (splitBlock a S W).p iz = 1 := by
  have h := positivePairs_sum S hW (fun iz => W iz.1 iz.2) (fun _ _ h => h)
  simp only [hrow] at h
  exact h.trans htotal

theorem pairLabel_mass (S : Finset B) (hW : ∀ i z, 0 ≤ W i z)
    (r : a.I → B → C) (v : C) :
    gridMass (splitBlock a S W) (pairLabel a S W r) v =
      ∑ i, ∑ z ∈ S, if r i z = v then W i z else 0 := by
  rw [gridMass, Finset.sum_filter]
  exact positivePairs_sum S hW (fun iz => if r iz.1 iz.2 = v then W iz.1 iz.2 else 0)
    (fun _ _ h => by simp [h])

theorem splitBlock_left (hW : ∀ i z, 0 ≤ W i z) (hrow : ∀ i, ∑ z ∈ S, W i z = a.p i)
    (k : a.I → C) :
    gridMass (splitBlock a S W) (pairLabel a S W (fun i _ => k i)) = gridMass a k := by
  funext z
  rw [pairLabel_mass S hW, gridMass, Finset.sum_filter]
  simp only [Finset.sum_ite_irrel, hrow, Finset.sum_const_zero]

theorem splitBlock_right (hW : ∀ i z, 0 ≤ W i z)
    (hs : ∀ i z, 0 < W i z → z ∈ S) :
    gridMass (splitBlock a S W) (pairLabel a S W (fun _ z => z)) =
      fun z => ∑ i, W i z := by
  funext z
  rw [pairLabel_mass S hW]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hz
    exact le_antisymm (hW i z) (not_lt.mp fun h => hz (hs i z h))

/-- Both marginals are exact identities for all labels, including those
outside the finite set of positive weights. -/
theorem CouplingRows.realize [MeasurableSpace V] {μ : Measure V} {f : V → B}
    {k : a.I → B} {N : B → Set B} (h : CouplingRows a μ f k N S)
    (htotal : ∑ i, a.p i = 1) :
    ∃ b : Family V, ∃ u w : b.I → B, (∀ i, 0 < b.p i) ∧ (∑ i, b.p i = 1) ∧
      gridMass b u = gridMass a k ∧ gridMass b w = cellProbability μ f ∧
      ∀ i, w i ∈ N (u i) := by
  let W := continuationWeight a μ f
  refine ⟨splitBlock a S W, pairLabel a S W (fun i _ => k i), pairLabel a S W (fun _ z => z),
    splitBlock_pos a S W, splitBlock_total h.nonneg h.row htotal,
    splitBlock_left h.nonneg h.row k, ?_, ?_⟩
  · exact (splitBlock_right h.nonneg h.support).trans (funext h.col)
  · intro iz
    exact h.nearby iz.val.1 iz.val.2 (splitBlock_pos a S W iz)

end JointCap
