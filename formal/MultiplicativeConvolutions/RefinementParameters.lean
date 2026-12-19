import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! Select the error-pricing parameter before the shift denominator;
then select the small annulus radius and mass. All are independent of
the stopped-prefix depth and of the number of refinement steps. -/
namespace MultiplicativeConvolutions.RefinementParameters

theorem exists_refinement_parameters (J : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ r : ℝ,0<r ∧ r<1 ∧ ∃ q : ℕ,Odd q ∧ 0<q ∧ ∃ d>0,4*d<1/(q:ℝ) ∧ ∃ β>0,
      -Real.log (1-r)+(β+(J:ℝ)/q)*((J:ℝ)*Real.log 2-Real.log r)≤η := by
  let r := 1-Real.exp (-η/2)
  have he : Real.exp (-η/2)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr : 0<r := sub_pos.mpr he
  have hr' : r<1 := sub_lt_self _ (Real.exp_pos _)
  have hL : -Real.log (1-r)=η/2 := by
    dsimp only [r]
    rw [sub_sub_cancel,Real.log_exp]
    ring
  let K := (J:ℝ)*Real.log 2-Real.log r
  have hK : 0≤K := sub_nonneg.mpr ((Real.log_nonpos hr.le hr'.le).trans
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))))
  obtain ⟨N,hN⟩ := exists_nat_ge (4*(J:ℝ)*(K+1)/η)
  let q := 2*N+1
  have hq : Odd q := ⟨N,by simp [q,two_mul]⟩
  have hq₀ : 0<q := by dsimp [q]; omega
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq₀
  have hNq : (N:ℝ)≤q := by exact_mod_cast (show N≤q by dsimp [q]; omega)
  have hqL := (div_le_iff₀ hη).mp (hN.trans hNq)
  let β := η/(4*(K+1))
  have hβ : 0<β := div_pos hη (by linarith)
  have hb : β*K≤η/4 := by
    dsimp only [β]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith only [hη]
  have hd : 0<1/(8*(q:ℝ)) := by positivity
  have hs : 4*(1/(8*(q:ℝ)))<1/(q:ℝ) := by field_simp; linarith
  refine ⟨r,hr,hr',q,hq,hq₀,_,hd,hs,β,hβ,?_⟩
  rw [hL]
  change η/2+(β+(J:ℝ)/q)*K≤η
  have hJK : ((J:ℝ)/q)*K≤η/4 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hq' (by norm_num)]
    nlinarith only [hqL,Nat.cast_nonneg (α:=ℝ) J]
  linarith only [hb,hJK]

end MultiplicativeConvolutions.RefinementParameters
