import DependentRotations.WeakDetect

/-!
# Continuous characters on the identity component kill its closed derived subgroup
-/

noncomputable section
namespace DependentRotations.Mixing
open scoped commutatorElement

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

theorem trivial_on_closedDerived (χ : K → ℂ) (hc : Continuous χ)
    (h₁ : χ 1 = 1) (hm : ∀ x, ∀ y ∈ Subgroup.connectedComponentOfOne K,
      χ (x*y) = χ x * χ y) : ∀ z ∈ closedDerived K, χ z = 1 := by
  let A := Subgroup.connectedComponentOfOne K
  have hi (x : K) (hx : x ∈ A) : χ x * χ x⁻¹ = 1 := by
    rw [← hm _ _ (A.inv_mem hx),mul_inv_cancel,h₁]
  let B : Subgroup K := {
    carrier := {x | x ∈ A ∧ χ x = 1}
    one_mem' := ⟨A.one_mem,h₁⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨A.mul_mem hx hy, by rw [hm x y hy,hx',hy',one_mul]⟩
    inv_mem' := by
      rintro x ⟨hx,hx'⟩
      exact ⟨A.inv_mem hx,by simpa only [hx',one_mul] using hi x hx⟩ }
  have hh : componentDerived K ≤ B := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    refine ⟨?_,?_⟩
    · rw [commutatorElement_def]
      exact A.mul_mem (A.mul_mem (A.mul_mem hx hy) (A.inv_mem hx)) (A.inv_mem hy)
    · rw [commutatorElement_def,hm _ _ (A.inv_mem hy),hm _ _ (A.inv_mem hx),hm _ y hy,
        mul_right_comm (χ x) (χ y),hi x hx,one_mul,hi y hy]
  have he : (componentDerived K : Set K) ⊆ {z | χ z = 1} :=
    fun z hz => (show z ∈ B from hh hz).2
  exact fun z hz => closure_minimal he (isClosed_eq hc continuous_const) hz

end DependentRotations.Mixing
