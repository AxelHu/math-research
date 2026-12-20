import ConditionalPowers.OriginalReturnNet

/-! Conversion to the dyadic upper box hypothesis consumed by the
set theorem. The fixed dilation of the separation scale is absorbed
by the explicit translation log(2b) of the continuous grid time. -/

noncomputable section
open Set Real Metric Filter Topology
open scoped Classical NNReal ENNReal
namespace ConditionalPowers.OriginalReturnInformation
open BoxProducts

variable {Y : Type} [MetricSpace Y]

theorem radius_eq (m : ℕ) :
    radius m = ENNReal.ofReal (exp (-(m*log 2))) := by
  rw [exp_neg,exp_nat_mul,exp_log (by norm_num),←inv_pow,
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  simp [radius, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]

theorem dyadic {s : Set Y} {d : ℝ≥0} {b M : ℝ} (hb : 0 < b)
    (bound : ∀ᶠ t : ℝ in atTop, PackingBound s (b * exp (-t)) (exp (t*d+M))) :
    coversAtMost s d := by
  let a := log (2*b)
  let T (m : ℕ) := m*log 2+a
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have tend : Tendsto T atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro x
    filter_upwards [Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop ((x-a)/log 2)] with m hm
    exact sub_le_iff_le_add.mp ((div_le_iff₀ h2).mp hm)
  intro u hu
  let C : ℝ≥0 := ⟨exp (a*d+M),(exp_pos _).le⟩
  refine ⟨C,?_⟩
  filter_upwards [tend.eventually bound] with m h
  obtain ⟨n,z,hn,cover⟩ := finite_net h
  refine ⟨n,fun i => closedBall (z i) (b*exp (-T m)),?_,?_,?_⟩
  · exact fun x hx => mem_iUnion.mpr (cover x hx)
  · intro i
    rw [radius_eq]
    apply ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply (dist_triangle_right x y (z i)).trans
    have hsum := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
    apply hsum.trans
    rw [← two_mul,← mul_assoc,show T m = m*log 2+a from rfl,neg_add,exp_add]
    have eq : 2*b*exp (-a) = 1 := by unfold a; rw [exp_neg,exp_log (by positivity),mul_inv_cancel₀ (by positivity)]
    exact le_of_eq (by rw [mul_left_comm,eq,mul_one])
  · rw [radius_eq, ENNReal.ofReal_rpow_of_pos (exp_pos _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    apply hn.trans
    change exp _ ≤ exp (a*d+M) * _
    rw [← exp_mul,← exp_add,exp_le_exp]
    dsimp [T]
    linarith [mul_le_mul_of_nonneg_left hu.le (mul_nonneg (Nat.cast_nonneg m) h2.le)]

end ConditionalPowers.OriginalReturnInformation
