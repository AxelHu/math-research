import DependentRotations.WeakLiftPlane

/-!
# Absorbing the component transverse to a lifted linear projection
-/

noncomputable section
namespace DependentRotations.Mixing

variable {V : Type*} [NormedRing V] [NormedAlgebra ℝ V]
  (Q : V →L[ℝ] V) {U W R : V}

theorem transverse_bound (hU : U = R + W + R*W) (hp : Q (Q U) = Q U)
    (hR : ‖Q R‖ ≤ (1/4)*‖R‖) (hW : ‖Q‖ * ‖W‖ ≤ 1/4) :
    ‖Q U‖ ≤ ‖R‖/2 + ‖Q‖ * ‖W - (U - Q U)‖ := by
  have he : Q U = (Q R + Q (R*W)) + Q (W - (U - Q U)) := by
    rw [map_sub,map_sub,hp,sub_self,sub_zero]
    have hu := congrArg Q hU
    rw [map_add,map_add] at hu
    rw [hu]
    abel
  have hmul : ‖Q (R*W)‖ ≤ (1/4)*‖R‖ := by
    calc
      _ ≤ ‖Q‖ * ‖R*W‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖R‖ * ‖W‖) := mul_le_mul_of_nonneg_left
        (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖Q‖ * ‖W‖) * ‖R‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hW (norm_nonneg _)
  calc
    _ = ‖(Q R + Q (R*W)) + Q (W - (U - Q U))‖ := congrArg norm he
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      exact add_le_add (((norm_add_le _ _).trans (add_le_add hR hmul)).trans
        (le_of_eq (by ring))) (Q.le_opNorm _)

theorem absorb_transverse (hU : U = R + W + R*W) (hp : Q (Q U) = Q U)
    (hr : ‖R‖ = ‖U-W‖) (hR : ‖Q R‖ ≤ (1/4)*‖R‖) (hW : ‖Q‖ * ‖W‖ ≤ 1/4) :
    ‖W-U‖ ≤ 2*(1+‖Q‖) * ‖W - (U - Q U)‖ := by
  have h := transverse_bound Q hU hp hR hW
  have ht := norm_sub_le_norm_sub_add_norm_sub W (U - Q U) U
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at ht
  rw [hr,norm_sub_rev U W] at h
  linarith

theorem small_lift_radius {A η : ℝ} (ha : 0 ≤ A) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (1+A)*r ≤ η ∧ ‖Q‖ * (A*r) ≤ 1/4 := by
  let r := min 1 (min (η/(1+A)) ((1/4)/(1+‖Q‖*A)))
  have hu : r ≤ 1 := min_le_left _ _
  have ht : r ≤ η/(1+A) := (min_le_right _ _).trans (min_le_left _ _)
  have hs : r ≤ (1/4)/(1+‖Q‖*A) := (min_le_right _ _).trans (min_le_right _ _)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,hu,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+A)).mp ht
  · linarith [(le_div_iff₀ (by positivity : 0 < 1+‖Q‖*A)).mp hs]

end DependentRotations.Mixing
