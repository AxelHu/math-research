import AnalyticOverlaps.FieldAttractor

/-!
# Schröder's equation on the entire invariant domain
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {Ω : Set ℂ} {F : ℂ → ℂ} {c a z : ℂ} {ρ : ℝ}

namespace Attractor

lemma product_analytic (h : Attractor Ω F c a ρ) :
    AnalyticOnNhd ℂ (factorProduct F c a) Ω := by
  apply DifferentiableOn.analyticOnNhd _ h.domain
  apply h.converges.tendstoLocallyUniformlyOn_finsetRange.differentiableOn _ h.domain
  apply Eventually.of_forall
  intro N
  induction N with
  | zero => simp [differentiableOn_const]
  | succ N ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul (h.factor_diff N)

lemma coordinate_analytic (h : Attractor Ω F c a ρ) : AnalyticOnNhd ℂ (koenigs F c a) Ω :=
  (analyticOnNhd_id.sub analyticOnNhd_const).mul h.product_analytic

lemma product_shift (h : Attractor Ω F c a ρ) (hz : z ∈ Ω) :
    factorProduct F c a z = dslope F c z / a * factorProduct F c a (F z) := by
  have hm : Multipliable (fun n : ℕ => ratioFactor F c a (n + 1) z) :=
    (h.converges.hasProd (h.maps hz)).multipliable
  exact tprod_eq_zero_mul' (f := fun n => ratioFactor F c a n z) hm

theorem linearizes (h : Attractor Ω F c a ρ) (hz : z ∈ Ω) :
    koenigs F c a (F z) = a * koenigs F c a z := by
  have hv := sub_smul_dslope F c z
  rw [smul_eq_mul, h.fixed] at hv
  rw [koenigs, koenigs, h.product_shift hz, ← hv]
  have ha := h.regular
  field_simp

lemma product_center (h : Attractor Ω F c a ρ) : factorProduct F c a c = 1 := by
  have he (n : ℕ) : ratioFactor F c a n c = 1 := by
    rw [ratioFactor, iterate_fixed h.fixed n, dslope_same, h.multiplier, div_self h.regular]
  simp [factorProduct, he]

lemma coordinate_center (h : Attractor Ω F c a ρ) : koenigs F c a c = 0 := by
  rw [koenigs, h.product_center, sub_self, zero_mul]

lemma normalized (h : Attractor Ω F c a ρ) : deriv (koenigs F c a) c = 1 := by
  have ht := ((hasDerivAt_id' c).sub_const c).mul
    (h.product_analytic c h.center).differentiableAt.hasDerivAt
  simpa [koenigs, h.product_center] using ht.deriv

lemma orbit_coordinate (h : Attractor Ω F c a ρ) (hz : z ∈ Ω) (n : ℕ) :
    koenigs F c a (F^[n] z) = a ^ n * koenigs F c a z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', h.linearizes (h.maps.iterate _ hz), ih, pow_succ', mul_assoc]

end Attractor
end AnalyticOverlaps.Field
