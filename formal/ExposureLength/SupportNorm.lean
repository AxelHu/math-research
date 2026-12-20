import ExposureLength.GraphBound

/-! A one-sided estimate on a ball controls the full operator norm
by testing both signs of each unit direction. -/

noncomputable section
namespace TangentChains.Depth

open Metric
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {r B D : ℝ}
    {g q : E →ₗ[ℝ] ℝ}

theorem norm_from_ball (hr : 0 < r) (hb : 0 ≤ B) (hd : D ≤ B*r)
    (hu : ∀ z : E, ‖z‖ ≤ r → q z ≤ g z + D) :
    ‖LinearMap.toContinuousLinearMap (q - g)‖ ≤ B := by
  have hv (z : E) (hz : ‖z‖ = 1) : q z - g z ≤ B := by
    have he : ‖r • z‖ ≤ r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hz,mul_one]
    have ht := hu _ he
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht
    apply le_of_mul_le_mul_left _ hr
    linarith only [ht,hd]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hb ?_
  intro z hz
  change ‖q z - g z‖ ≤ B
  rw [Real.norm_eq_abs,abs_le]
  have hn := hv (-z) (by rwa [norm_neg])
  rw [map_neg,map_neg] at hn
  exact ⟨by linarith only [hn],hv z hz⟩

theorem finite_ball_bound [Fintype ι] (x : E) (r : ℝ) (hr : 0 < r)
    (F : ι → E →ₗ[ℝ] ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ closedBall x r, ∀ i, |F i p| ≤ M := by
  let A (i : ι) := ‖LinearMap.toContinuousLinearMap (F i)‖
  have hn (i : ι) : 0 ≤ A i := norm_nonneg _
  let C := ∑ i, A i
  have hc : 0 ≤ C := Finset.sum_nonneg fun i _ => hn i
  have hs : 0 ≤ ‖x‖ + r := add_nonneg (norm_nonneg _) hr.le
  refine ⟨C * (‖x‖ + r) + 1,add_pos_of_nonneg_of_pos (mul_nonneg hc hs) one_pos,?_⟩
  intro p hp i
  have hi : A i ≤ C := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have hv : ‖p‖ ≤ ‖x‖ + r := by
    have ht := norm_add_le x (p-x)
    rw [add_comm x,sub_add_cancel] at ht
    rw [mem_closedBall,dist_eq_norm] at hp
    exact ht.trans (add_le_add_right hp _)
  rw [← Real.norm_eq_abs]
  exact ((LinearMap.toContinuousLinearMap (F i)).le_opNorm p).trans
    ((mul_le_mul hi hv (norm_nonneg _) hc).trans (lt_add_one _).le)

end TangentChains.Depth
