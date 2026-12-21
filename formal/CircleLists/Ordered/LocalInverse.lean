import CircleLists.Ordered.Radial

/-! Exact commutation of each inverse with a spatial projection from rowwise support or disjointness. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : I → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
variable [∀ i, CompleteSpace (K i)]
variable (P : (i : I) → H →L[ℂ] K i) (s : Finset I)

theorem commutes (E : H →L[ℂ] H) (he : adjoint E = E)
    (h : ∀ i ∈ s, (P i).comp E = P i ∨ (P i).comp E = 0) :
    solve P s * E = E * solve P s := by
  have he' (x y : H) : ⟪E x,y⟫_ℂ = ⟪x,E y⟫_ℂ := by
    rw [←adjoint_inner_left,he]
  have hv : block P s * E = E * block P s := by
    ext x
    apply ext_inner_right ℂ
    intro y
    rw [mul_apply,mul_apply,he',block_form,block_form]
    refine sum_congr rfl (fun i hi => ?_)
    change ⟪((P i).comp E) x,P i y⟫_ℂ = ⟪P i x,((P i).comp E) y⟫_ℂ
    rcases h i hi with hh|hh
    · rw [hh]
    · simp [hh]
  have ha : system P s * E = E * system P s := by
    rw [system,add_mul,mul_add,one_mul,mul_one,hv]
  calc
    _ = solve P s * E * (system P s * solve P s) := by rw [right,mul_one]
    _ = _ := by
      rw [←mul_assoc, mul_assoc (solve P s) E,←ha,←mul_assoc,left,one_mul]

theorem localize {J : Type*} (t : Finset J) (R : J → H →L[ℂ] H)
    (hs : ∑ j ∈ t, R j = 1) (he : ∀ j ∈ t, adjoint (R j) = R j)
    (hp : ∀ j ∈ t, R j * R j = R j)
    (h : ∀ j ∈ t, ∀ i ∈ s, (P i).comp (R j) = P i ∨ (P i).comp (R j) = 0) :
    ∑ j ∈ t, R j * solve P s * R j = solve P s := by
  calc
    _ = ∑ j ∈ t, R j * solve P s := by
      apply sum_congr rfl
      intro j hj
      rw [mul_assoc,commutes P s _ (he j hj) (h j hj),←mul_assoc,hp j hj]
    _ = _ := by rw [←Finset.sum_mul,hs,one_mul]

end Hilbert

end CircleLists.Ordered
