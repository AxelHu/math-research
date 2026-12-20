import TangentChains.LiftRows

/-! A normal to the Euclidean ball is a nonnegative multiple
of its point of contact. No nonzero hypothesis on the normal is needed. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ}

theorem sq_scale (r : ℝ) (x : Vec n) : sq (r • x) = r^2 * sq x := by
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem pairing_scale (r : ℝ) (x y : Vec n) : pairing x (r • y) = r * pairing x y := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ball_coordinates (H : Vec n × ℝ →ₗ[ℝ] ℝ) :
    ∃ v : Vec n, ∃ u : ℝ, ∀ x : Vec n, ∀ t : ℝ, H (x,t) = pairing v x + u*t := by
  refine ⟨fun i => H (Pi.single i 1,0),H (0,1),?_⟩
  intro x t
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Vec n) := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  let L := LinearMap.inl ℝ (Vec n) ℝ
  have he : (x,t) = L x + t • ((0,1) : Vec n × ℝ) := by simp [L]
  conv_lhs => rw [he,map_add,map_smul,smul_eq_mul,hx,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,pairing,L,LinearMap.inl_apply]
  rw [mul_comm t]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem ball_normal (H : Vec n × ℝ →ₗ[ℝ] ℝ) {z : Vec n} {s : ℝ}
    (hz : sq z + s^2 ≤ 1) (hmax : ∀ x : Vec n, ∀ t : ℝ,
      sq x + t^2 ≤ 1 → H (x,t) ≤ H (z,s)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x : Vec n, ∀ t : ℝ, H (x,t) = r * (pairing z x + s*t) := by
  obtain ⟨v,u,h⟩ := ball_coordinates H
  let r := Real.sqrt (sq v + u^2)
  have hsq : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = sq v + u^2 := Real.sq_sqrt (add_nonneg hsq (sq_nonneg _))
  have hm : r ≤ H (z,s) := by
    rcases hr.eq_or_lt with h0|hp
    · rw [← h0]
      have hzero := hmax 0 0 (by simp [sq])
      change H 0 ≤ H (z,s) at hzero
      rwa [map_zero] at hzero
    have hv : sq (r⁻¹ • v) + (r⁻¹*u)^2 ≤ 1 := by
      rw [sq_scale,mul_pow,← mul_add,← he,← mul_pow,inv_mul_cancel₀ hp.ne']
      norm_num
    have hh := hmax _ _ hv
    rw [h,pairing_scale] at hh
    have hvv : pairing v v = sq v := by simp only [pairing,sq,pow_two]
    rw [hvv] at hh
    calc
      r = r⁻¹ * (sq v + u^2) := by
        rw [← he,pow_two,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
      _ = _ := by ring
      _ ≤ _ := hh
  rw [h] at hm
  have hn : 0 ≤ sq (v - r • z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : sq (v - r • z) + (u - r*s)^2 ≤ 0 := by
    rw [sq_formula,pairing_scale,sq_scale]
    nlinarith only [he,mul_le_mul_of_nonneg_left hm hr,
      mul_le_mul_of_nonneg_left hz (sq_nonneg r)]
  have hv0 : sq (v - r • z) = 0 := by linarith only [hn,hsum,sq_nonneg (u-r*s)]
  have hu0 : u = r*s := sub_eq_zero.mp <| sq_eq_zero_iff.mp
    (by linarith only [hn,hsum,sq_nonneg (u-r*s)])
  have hv : v = r • z := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hv0 i
      (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  refine ⟨r,hr,?_⟩
  intro x t
  rw [h,hv,hu0,mul_add,mul_assoc]
  refine congrArg (· + _) ?_
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

end TangentChains.Marked
