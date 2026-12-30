module
public import CommutingLifts.JetNextSimultaneous
public import Mathlib.Algebra.Module.BigOperators

/-!
# Simultaneous linear lift and the triangular eigenvector calculation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Lift

variable {K V E I : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [Fintype I] [Fintype E]

def whole (F : I → E → V) := ∑ i, ∑ c, F i c

def lift (δ : E → K) (H : E → V) := ∑ c, δ c • H c

variable {F : I → E → V} {A : I → E → V →ₗ[K] V} {δ : E → K} {H : E → V}
  {D : I → V →ₗ[K] V} {χ : I → K}

/-- Sum of the successive simple operators. -/
def shifts (A : I → E → V →ₗ[K] V) (i : I) := ∑ c, A i c

omit [Fintype I] in
lemma shifts_on (add : ∀ i c d, A i d (H c) = if c = d then F i c else 0)
    (δ : E → K) (i : I) :
    shifts A i (lift δ H) = ∑ c, δ c • F i c := by
  unfold lift
  rw [map_sum]
  apply sum_congr rfl
  intro c _
  rw [map_smul]
  unfold shifts
  simp only [LinearMap.sum_apply, add, sum_ite_eq, mem_univ, ite_true]

lemma falls (drop : ∀ i j c, D i (F j c) =
    χ i • F j c - if i = j then δ c • F j c else 0) (i : I) :
    D i (whole F) = χ i • whole F - ∑ c, δ c • F i c := by
  unfold whole
  simp only [map_sum, drop, smul_sum, sum_sub_distrib]
  congr 1
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

omit [Fintype I] in
lemma constant (wt : ∀ i c, D i (H c) = χ i • H c) (δ : E → K) (i : I) :
    D i (lift δ H) = χ i • lift δ H := by
  unfold lift
  simp only [map_sum, map_smul, wt, smul_sum]
  apply sum_congr rfl
  intro c _
  exact smul_comm _ _ _

theorem joint
    (add : ∀ i c d, A i d (H c) = if c = d then F i c else 0)
    (wt : ∀ i c, D i (H c) = χ i • H c)
    (drop : ∀ i j c, D i (F j c) =
      χ i • F j c - if i = j then δ c • F j c else 0)
    (row : ∀ i, shifts A i (whole F) = 0) (i : I) :
    (D i + shifts A i) (lift δ H + whole F) = χ i • (lift δ H + whole F) := by
  rw [LinearMap.add_apply, map_add, map_add, row, add_zero, constant wt, falls drop,
    shifts_on add, smul_add, add_assoc, sub_add_cancel]

theorem triangular
    (add : ∀ i c d, A i d (H c) = if c = d then F i c else 0)
    (wt : ∀ i c, D i (H c) = χ i • H c)
    (drop : ∀ i j c, D i (F j c) =
      χ i • F j c - if i = j then δ c • F j c else 0)
    (row : ∀ i, shifts A i (whole F) = 0)
    (Q : V ≃ₗ[K] V) (top : V →ₗ[K] V)
    (conj : ∀ i x, (D i + shifts A i) (Q x) = Q (D i x))
    (extract : ∀ x, (∀ i, D i x = χ i • x) → top (Q x) = x)
    (high : ∀ c, top (H c) = H c) (low : top (whole F) = 0) :
    Q (lift δ H) = lift δ H + whole F := by
  let x := Q.symm (lift δ H + whole F)
  have eq : Q x = lift δ H + whole F := Q.apply_symm_apply _
  have mem (i : I) : D i x = χ i • x := by
    apply Q.injective
    rw [← conj, map_smul, eq]
    exact joint add wt drop row i
  have hx := extract x mem
  rw [eq, map_add, low, add_zero] at hx
  have he : top (lift δ H) = lift δ H := by simp [lift, high]
  rw [he] at hx
  exact (congrArg Q hx).trans eq
end Lift

end JetNext

end
end CommutingLifts
