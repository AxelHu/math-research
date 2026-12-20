import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
open Real
namespace ConditionalPowers.OriginalDustExponent
theorem blockCost {n M H:ℕ} (h:0<H) (bound:M^H≤4^n) {s:ℝ} (enough:((H:ℝ)⁻¹)≤1-s):
    ((4:ℝ)^n)⁻¹*(M:ℝ)≤(((4:ℝ)^n)⁻¹)^s:=by
  let T:ℝ:=4^n
  have tp:0<T:=by dsimp [T];positivity
  have big:1≤T:=one_le_pow₀ (by norm_num)
  have weight:(M:ℝ)≤T^((H:ℝ)⁻¹):=by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) tp.le (by exact_mod_cast h)).mpr
    rw [Real.rpow_natCast];dsimp only [T];exact_mod_cast bound
  change T⁻¹*(M:ℝ)≤(T⁻¹)^s
  calc
    _≤T⁻¹*T^((H:ℝ)⁻¹):=mul_le_mul_of_nonneg_left weight (inv_nonneg.mpr tp.le)
    _=T^((H:ℝ)⁻¹-1):=by rw [Real.rpow_sub tp,Real.rpow_one,div_eq_inv_mul]
    _≤T^(-s):=Real.rpow_le_rpow_of_exponent_le big (by linarith)
    _=_:=by rw [Real.inv_rpow tp.le,Real.rpow_neg tp.le]
theorem bridge {a c s r:ℝ} (ha:0<a) (hs:0≤s) (hc:0≤c) (diff:c≤a^s) {b:ℕ}
    (lo:a^(b+1)<r):c^b≤a^(-s)*r^s:=by
  have eq:(a^s)^b=(a^b)^s:=by rw [←Real.rpow_natCast,←Real.rpow_mul ha.le,mul_comm s,Real.rpow_mul ha.le,Real.rpow_natCast]
  have cmp:a^b≤r/a:=(le_div_iff₀ ha).mpr (by simpa only [pow_succ] using lo.le)
  calc
    _≤(a^s)^b:=pow_le_pow_left₀ hc diff _
    _=(a^b)^s:=eq
    _≤(r/a)^s:=Real.rpow_le_rpow (pow_nonneg ha.le _) cmp hs
    _=_:=by rw [Real.div_rpow ((pow_pos ha _).trans lo).le ha.le,Real.rpow_neg ha.le,div_eq_inv_mul]
#print axioms blockCost
#print axioms bridge
end ConditionalPowers.OriginalDustExponent
