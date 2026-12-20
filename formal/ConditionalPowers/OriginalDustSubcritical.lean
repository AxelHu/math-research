import ConditionalPowers.OriginalDustExponent
import ConditionalPowers.OriginalDustSmallBall
import Mathlib.Tactic
noncomputable section
open Set Filter Topology Real Metric MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustSubcritical
open OriginalDustSource OriginalDustLattice
theorem cap {t:ℝ} (ht:0≤t) (hl:t≤2) (h:∀ H:ℕ,∃ n M:ℕ,0<n ∧ 0<M ∧ M^H≤4^n ∧ Burst t n M)
    {s:ℝ} (hs:0≤s) (sl:s<1):∃ C:ℝ,0<C ∧ ∀ y r:ℝ,0<r → r≤1 → (law t).real (ball y r)≤C*r^s:=by
  obtain ⟨k,large⟩:=exists_nat_one_div_lt (sub_pos.mpr sl)
  obtain ⟨n,M,np,_,size,good⟩:=h (k+1)
  let a:ℝ:=((4:ℝ)^n)⁻¹
  have ap:0<a:=by dsimp [a];positivity
  have lt:a<1:=inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) np.ne')
  have w:a*(M:ℝ)≤a^s:=OriginalDustExponent.blockCost (Nat.succ_pos k) size (by simpa only [Nat.cast_succ,one_div] using large.le)
  refine ⟨a^(-s),Real.rpow_pos_of_pos ap _,?_⟩
  intro y r rp rl
  obtain ⟨b,lo,hi⟩:=exists_nat_pow_near_of_lt_one rp rl ap lt
  have mb:=OriginalDustSmallBall.iterate ht hl good b y
  have fin:((((4:ℝ≥0∞)⁻¹)^n)*(M:ℝ≥0∞))^b≠∞:=ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (by simp))
  have bd:=ENNReal.toReal_mono fin mb
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at bd
  have mono:(law t).real (ball y r)≤(law t).real (ball y (a^b)):=ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (ball_subset_ball hi))
  apply mono.trans
  apply le_trans (b:= (a*(M:ℝ))^b)
  · simpa only [a,inv_pow] using bd
  · exact OriginalDustExponent.bridge ap hs (mul_nonneg ap.le (Nat.cast_nonneg _)) w lo
#print axioms cap
end ConditionalPowers.OriginalDustSubcritical
