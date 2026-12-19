import Mathlib.Analysis.SpecialFunctions.Exp

/-! Turning a fixed-block Azuma bound into the real-depth exponential
lower tail: a partial last block costs at most one fixed block. -/
noncomputable section
namespace MultiplicativeConvolutions.BlockTailScaling

theorem floor_blocks_depth (r t : ℝ) (hr : 0<r) (ht : 0≤t) :
    let N := ⌊t/r⌋₊
    (N:ℝ)*r≤t ∧ t-r<(N:ℝ)*r := by
  intro N
  have h := Nat.floor_le (div_nonneg ht hr.le : 0≤t/r)
  have h' := Nat.lt_floor_add_one (t/r)
  change (N:ℝ)≤t/r at h
  change t/r<(N:ℝ)+1 at h'
  exact ⟨(le_div_iff₀ hr).mp h,by
    have E := (div_lt_iff₀ hr).mp h'
    rw [add_mul,one_mul] at E
    linarith only [E]⟩

theorem floor_blocks_target (r t u v : ℝ) (hr : 0<r) (hu : 0≤u) (huv : u<v)
    (ht : r*v/(v-u)≤t) :
    let N := ⌊t/r⌋₊
    u*t≤(N:ℝ)*r*v := by
  intro N
  have hv : 0<v := hu.trans_lt huv
  have ht₀ : 0≤t := (div_nonneg (mul_nonneg hr.le hv.le) (sub_nonneg.mpr huv.le)).trans ht
  have hN := (floor_blocks_depth r t hr ht₀).2
  have h := (div_le_iff₀ (sub_pos.mpr huv)).mp ht
  have H := mul_lt_mul_of_pos_right hN hv
  linarith only [h,H]

theorem exponential_from_blocks (r t η M : ℝ) (hr : 0<r) (hη : 0<η) (hM : 0<M)
    (ht : 2*r≤t) :
    let N := ⌊t/r⌋₊
    Real.exp (-(η*N)^2/(2*N*M^2))≤Real.exp (-(η^2/(4*r*M^2))*t) := by
  intro N
  have ht₀ : 0≤t := (mul_nonneg (by norm_num) hr.le).trans ht
  have hN := (floor_blocks_depth r t hr ht₀).2
  change t-r<(N:ℝ)*r at hN
  have hN₀ : 0<(N:ℝ) := by
    have h := (show 0≤t-r from by linarith only [ht,hr]).trans_lt hN
    exact pos_of_mul_pos_left h hr.le
  apply Real.exp_le_exp.mpr
  have hEq : (η*(N:ℝ))^2/(2*(N:ℝ)*M^2)=η^2*(N:ℝ)/(2*M^2) := by
    field_simp [hN₀.ne',hM.ne']
  rw [neg_div,hEq]
  have H : t≤2*(N:ℝ)*r := by linarith only [hN,ht]
  have hCross := mul_le_mul_of_nonneg_left H (sq_nonneg η)
  have hP : 0<4*r*M^2 := by positivity
  have hQ : 0<2*M^2 := by positivity
  have h' : η^2/(4*r*M^2)*t≤η^2*(N:ℝ)/(2*M^2) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hP hQ]
    nlinarith only [mul_le_mul_of_nonneg_right hCross (show 0≤2*M^2 by positivity)]
  simpa only [neg_mul] using neg_le_neg h'

end MultiplicativeConvolutions.BlockTailScaling
