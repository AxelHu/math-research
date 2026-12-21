import CutOverlaps.GridNeighbors

/-! A tail within C coarse meshes of a fixed coordinate has at
most (2 C + 1)^d possible parent cells, uniformly in the level. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Angles
open Phase

def boxes (I : Type*) [Fintype I] (C : ℕ) := (2*C+1)^Fintype.card I

theorem neighbor {j C : ℕ} {x y θ : ℝ} (near : |x-y| ≤ C*period j) :
    digit j θ x ≤ digit j θ y + C := by
  by_contra! high
  have gap : (digit j θ y:ℝ)+C+1 ≤ digit j θ x := by
    exact_mod_cast (show digit j θ y + C + 1 ≤ digit j θ x by omega)
  linarith only [mul_le_mul_of_nonneg_right gap (period_pos j).le,lower j θ x,
    upper j θ y,(abs_le.mp near).2]

variable {A I : Type*} [Fintype I] [MeasurableSpace A]

theorem spatial_cells (d : Coding A I) (j C : ℕ) (x : Path A) :
    ∃ U : Finset (Set (Path A)), U.card ≤ boxes I C ∧
      (∀ S ∈ U, MeasurableSet S) ∧
      ∀ y, (∀ i, |d.value x i - d.value y i| ≤ C*period j) →
        (d.cell 0 j).atPoint y ∈ U := by
  let z := d.label 0 j x
  let S (e : I → Fin (2*C+1)) :=
    {y : Path A | d.label 0 j y = fun i => z i + ((e i).val:ℤ) - C}
  refine ⟨Finset.univ.image S,Finset.card_image_le.trans ?_,?_,?_⟩
  · simp [boxes]
  · intro U hU
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hU
    exact d.label_measurable _ _ (measurableSet_singleton _)
  intro y near
  let w := d.label 0 j y
  have lo (i) : z i ≤ w i + C := neighbor (near i)
  have hi (i) : w i ≤ z i + C := neighbor (by rw [abs_sub_comm]; exact near i)
  let e : I → Fin (2*C+1) := fun i =>
    ⟨(w i + C - z i).toNat,by have := hi i; omega⟩
  have eq : w = fun i => z i + ((e i).val:ℤ) - C := by
    funext i
    have := lo i
    dsimp only [e]
    omega
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  change {u : Path A | d.label 0 j u = _} = {u : Path A | d.label 0 j u = w}
  rw [eq]

end CutOverlaps.Angles
