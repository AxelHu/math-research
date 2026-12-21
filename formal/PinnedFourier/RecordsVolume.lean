import PinnedFourier.RecordsNormal
import PinnedFourier.RecordsLattice

/-! Transversality from three successive normal tests. Instead of a
Gram--Schmidt basis we allow arbitrary unit normals to the earlier
rows. The determinant of the matrix of normals costs at most 24. -/

open Finset Matrix
noncomputable section
namespace PinnedFourier.Records

theorem det_four {A : Frame} (ha : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ 24 := by
  have h : ∀ i, |A.mulVec (Pi.single (0 : Four) 1) i| ≤ 1 := by
    intro i
    rw [Matrix.mulVec_single_one]
    exact ha i 0
  simpa using inverse_coordinate ha h 0

theorem triangular_volume {A E : Frame} {ρ : ℝ} (hr : 0 ≤ ρ)
    (he : ∀ j, IsUnitVec (E j))
    (hoff : ∀ i j, i < j → dotProduct (A i) (E j) = 0)
    (hone : dotProduct (A 0) (E 0) = 1)
    (hdiag : ∀ j, j ≠ 0 → ρ ≤ |dotProduct (A j) (E j)|) :
    ρ^3 / 24 ≤ |A.det| := by
  have ht : (A * E.transpose).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hoff i j (OrderDual.toDual_lt_toDual.mp hij)
  have heq := (A * E.transpose).det_of_lowerTriangular ht
  rw [Matrix.det_mul,Matrix.det_transpose,Fin.prod_univ_four] at heq
  have hl : ρ^3 ≤ |A.det * E.det| := by
    rw [heq,abs_mul,abs_mul,abs_mul]
    change _ ≤ |dotProduct (A 0) (E 0)| * |dotProduct (A 1) (E 1)| *
      |dotProduct (A 2) (E 2)| * |dotProduct (A 3) (E 3)|
    rw [hone,abs_one,one_mul,show ρ^3 = ρ * ρ * ρ by ring]
    exact mul_le_mul (mul_le_mul (hdiag 1 (by decide)) (hdiag 2 (by decide)) hr
      (abs_nonneg _)) (hdiag 3 (by decide)) hr (by positivity)
  rw [abs_mul] at hl
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mpr (hl.trans
    (mul_le_mul_of_nonneg_left (det_four fun i j => (he i).bound j) (abs_nonneg _)))

variable {V : Type*}

def normalNet (D : Finset V) (vec : V → Vec) (ρ : ℝ) : Net V where
  tags := D
  eligible S v := ∃ e : Vec, IsUnitVec e ∧ (∀ i ∈ S, dotProduct (vec i) e = 0) ∧
      ρ ≤ |dotProduct (vec v) e|

theorem normalNet_volume [DecidableEq V] {D : Finset V} {vec : V → Vec} {ρ : ℝ}
    (hr : 0 ≤ ρ) (hv : ∀ v ∈ D, IsUnitVec (vec v))
    {q : Quad V} (hq : q ∈ (normalNet D vec ρ).quads) :
    ρ^3 / 24 ≤ |(q.frame vec).det| := by
  obtain ⟨hfirst,_,_,_,_,⟨e₁,h₁,o₁,d₁⟩,⟨e₂,h₂,o₂,d₂⟩,⟨e₃,h₃,o₃,d₃⟩⟩ :=
    (normalNet D vec ρ).mem_quads.mp hq
  have h₀ := hv q.first hfirst
  let E : Frame := Matrix.of ![vec q.first,e₁,e₂,e₃]
  apply triangular_volume (E := E) hr
  · intro i
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  · intro i j hij
    have h01 := o₁ q.first (by simp)
    have h02 := o₂ q.first (by simp)
    have h12 := o₂ q.second (by simp)
    have h03 := o₃ q.first (by simp)
    have h13 := o₃ q.second (by simp)
    have h23 := o₃ q.third (by simp)
    fin_cases i <;> fin_cases j <;>
      first | exact h01 | exact h02 | exact h12 | exact h03 | exact h13 | exact h23
            | exact absurd hij (by decide)
  · exact h₀
  · intro i hi
    fin_cases i <;> first | exact (hi rfl).elim | exact d₁ | exact d₂ | exact d₃

end PinnedFourier.Records
