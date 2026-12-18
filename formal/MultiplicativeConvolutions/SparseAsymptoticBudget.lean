import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Uniform choice of a small exceptional fraction and a binomial
weight. The resulting explicit covering count is bounded by a
constant times any prescribed positive power of the frequency scale,
uniformly in the chosen group length at the exponent level. -/
noncomputable section
namespace MultiplicativeConvolutions.SparseAsymptoticBudget

theorem choose_small_cover_rate {a b C γ : ℝ}
    (ha : 0<a) (hB : 0≤b) (hC : 0≤C) (hγ : 0<γ) :
    ∃ θ κ : ℝ,0<θ ∧ θ≤1 ∧ 0<κ ∧ κ≤1/8 ∧ κ*(b+C-Real.log θ)+Real.log (1+θ)≤a*γ := by
  let θ := min (1/2) (a*γ/4)
  have hθ : 0<θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ≤1 := (min_le_left _ _).trans (by norm_num)
  have hθγ : θ≤a*γ/4 := min_le_right _ _
  let L := b+C-Real.log θ
  have hL : 0≤L := by
    dsimp [L]
    have H := Real.log_nonpos hθ.le hθ1
    linarith only [hB,hC,H]
  let κ := min (1/8) (a*γ/(4*(L+1)))
  have hκ : 0<κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ≤1/8 := min_le_left _ _
  have W := (le_div_iff₀ (show 0<4*(L+1) by positivity)).mp (min_le_right (1/8:ℝ) (a*γ/(4*(L+1))))
  change κ*(4*(L+1))≤a*γ at W
  have hLog : Real.log (1+θ)≤θ := by
    have H := Real.log_le_sub_one_of_pos (show 0<1+θ by positivity)
    linarith only [H]
  exact ⟨θ,κ,hθ,hθ1,hκ,hκ1,by change κ*L+Real.log (1+θ)≤a*γ; nlinarith only [W,hLog,hθγ,hκ,ha,hγ]⟩

theorem bound_cover_budget_by_power {a b C γ θ κ m R Q n0 k0 : ℝ} {n k : ℕ}
    (ha : 0<a) (hB : 0≤b) (hC : 0≤C)
    (hθ0 : 0<θ) (hθ1 : θ≤1) (hκ : 0≤κ)
    (hm : 1≤m) (hR : 1≤R) (hQ : 1≤Q)
    (hQlog : Real.log Q≤m*b+C)
    (hN : (n:ℝ)≤Real.log R/(m*a)+n0) (hK : (k:ℝ)≤κ*n+k0)
    (hRate : κ*(b+C-Real.log θ)+Real.log (1+θ)≤a*γ) :
    Q^k*((1+θ)^n/θ^k)≤
      Real.exp (k0*(m*b+C-Real.log θ)+n0*(κ*(m*b+C-Real.log θ)+Real.log (1+θ)))*R^γ := by
  have hm0 : 0<m := zero_lt_one.trans_le hm
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have hθLog := Real.log_nonpos hθ0.le hθ1
  have hPosLog := Real.log_nonneg hR
  have hLog1 : 0≤Real.log (1+θ) := Real.log_nonneg (by linarith only [hθ0])
  let W := m*b+C-Real.log θ
  let V := κ*W+Real.log (1+θ)
  have hW : 0≤W := by dsimp [W]; nlinarith only [mul_nonneg hm0.le hB,hC,hθLog]
  have hV : 0≤V := add_nonneg (mul_nonneg hκ hW) hLog1
  have hWm : W≤m*(b+C-Real.log θ) := by
    dsimp [W]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (hθLog.trans hC))]
  have hVm : V≤m*(a*γ) := by
    calc
      _ ≤ κ*(m*(b+C-Real.log θ))+m*Real.log (1+θ) :=
        add_le_add (mul_le_mul_of_nonneg_left hWm hκ) (by
          exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hm hLog1))
      _ = m*(κ*(b+C-Real.log θ)+Real.log (1+θ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRate hm0.le
  have hVrate : V/(m*a)≤γ := (div_le_iff₀ (mul_pos hm0 ha)).mpr (by nlinarith only [hVm])
  have hExp : (k:ℝ)*(Real.log Q-Real.log θ)+(n:ℝ)*Real.log (1+θ)≤
      k0*W+n0*V+γ*Real.log R := by
    calc
      _ ≤ (k:ℝ)*W+(n:ℝ)*Real.log (1+θ) :=
        by have H := mul_le_mul_of_nonneg_left (sub_le_sub_right hQlog (Real.log θ)) (show 0≤(k:ℝ) by positivity); linarith only [H]
      _ ≤ (κ*n+k0)*W+(n:ℝ)*Real.log (1+θ) := by have H := mul_le_mul_of_nonneg_right hK hW; linarith only [H]
      _ = (n:ℝ)*V+k0*W := by dsimp [V]; ring
      _ ≤ (Real.log R/(m*a)+n0)*V+k0*W := by have H := mul_le_mul_of_nonneg_right hN hV; linarith only [H]
      _ = k0*W+n0*V+(V/(m*a))*Real.log R := by ring
      _ ≤ _ := by have H := mul_le_mul_of_nonneg_right hVrate hPosLog; linarith only [H]
  have E1 : Q^k=Real.exp ((k:ℝ)*Real.log Q) := by rw [Real.exp_nat_mul,Real.exp_log hQ0]
  have E2 : θ^k=Real.exp ((k:ℝ)*Real.log θ) := by rw [Real.exp_nat_mul,Real.exp_log hθ0]
  have E3 : (1+θ)^n=Real.exp ((n:ℝ)*Real.log (1+θ)) := by rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [E1,E2,E3,←Real.exp_sub,←Real.exp_add,Real.rpow_def_of_pos hR0,←Real.exp_add,Real.exp_le_exp]
  nlinarith only [hExp]

end MultiplicativeConvolutions.SparseAsymptoticBudget
