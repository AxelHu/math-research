import AnalyticOverlaps.FieldMetric
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# The linearizing coordinate as a holomorphic infinite product

Only the distance to the fixed point needs to decrease geometrically.
The multiplier can be much smaller than the radial contraction factor.
There is no hypothesis comparing its modulus with the square of that
factor.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

structure Attractor (Ω : Set ℂ) (F : ℂ → ℂ) (c : ℂ) (a : ℂ) (ρ : ℝ) : Prop where
  domain : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  analytic : AnalyticOnNhd ℂ F Ω
  maps : MapsTo F Ω Ω
  center : c ∈ Ω
  fixed : F c = c
  multiplier : deriv F c = a
  regular : a ≠ 0
  nonneg : 0 ≤ ρ
  small : ρ < 1
  radial : ∀ z ∈ Ω, ‖F z - c‖ ≤ ρ * ‖z - c‖

def ratioFactor (F : ℂ → ℂ) (c a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  dslope F c (F^[n] z) / a

def factorProduct (F : ℂ → ℂ) (c a z : ℂ) : ℂ :=
  ∏' n : ℕ, ratioFactor F c a n z

def koenigs (F : ℂ → ℂ) (c a z : ℂ) : ℂ := (z - c) * factorProduct F c a z

variable {Ω : Set ℂ} {F : ℂ → ℂ} {c a z : ℂ} {ρ : ℝ}

namespace Attractor

lemma orbit_bound (h : Attractor Ω F c a ρ) (hz : z ∈ Ω) (n : ℕ) :
    ‖F^[n] z - c‖ ≤ ρ ^ n * ‖z - c‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact (h.radial _ (h.maps.iterate n hz)).trans (mul_le_mul_of_nonneg_left ih h.nonneg)

lemma approaches (h : Attractor Ω F c a ρ) (hz : z ∈ Ω) :
    Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (h.orbit_bound hz)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.small).mul_const ‖z - c‖)

lemma slope_analytic (h : Attractor Ω F c a ρ) :
    AnalyticOnNhd ℂ (dslope F c) Ω :=
  ((Complex.differentiableOn_dslope (h.domain.mem_nhds h.center)).mpr
    h.analytic.differentiableOn).analyticOnNhd h.domain

lemma factor_diff (h : Attractor Ω F c a ρ) (n : ℕ) :
    DifferentiableOn ℂ (ratioFactor F c a n) Ω := by
  have hi : DifferentiableOn ℂ (F^[n]) Ω :=
    h.analytic.differentiableOn.iterate h.maps n
  exact (h.slope_analytic.differentiableOn.comp hi (h.maps.iterate n)).div_const a

theorem converges (h : Attractor Ω F c a ρ) :
    HasProdLocallyUniformlyOn (ratioFactor F c a) (factorProduct F c a) Ω := by
  obtain ⟨R, hR, hΩ⟩ := h.bounded.subset_closedBall_lt 0 c
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (h.domain.mem_nhds h.center)
  let K := closedBall c (s / 2)
  have hk : K ⊆ Ω := (closedBall_subset_ball (by linarith : s / 2 < s)).trans hsub
  obtain ⟨C, hC, hbound⟩ := compact_upper (isCompact_closedBall _ _) (h.slope_analytic.mono hk)
  have ht : Tendsto (fun n : ℕ => ρ ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.small).mul_const R
  let u : ℕ → ℝ := fun n => C * (ρ ^ n * R) / ‖a‖
  have hu : Summable u :=
    ((summable_geometric_of_lt_one h.nonneg h.small).mul_right R).mul_left C |>.div_const ‖a‖
  let g : ℕ → ℂ → ℂ := fun n z => ratioFactor F c a n z - 1
  have hg : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Ω, ‖g n z‖ ≤ u n := by
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < s / 2))]
      with n hn z hz
    have h₁ : ‖F^[n] z - c‖ ≤ ρ ^ n * R := (h.orbit_bound hz n).trans
      (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp (hΩ hz))
        (pow_nonneg h.nonneg n))
    have h₂ : F^[n] z ∈ K := mem_closedBall.mpr (by rw [dist_eq_norm]; exact h₁.trans hn.le)
    have h₃ := hbound c (mem_closedBall_self (by positivity)) (F^[n] z) h₂
    rw [dslope_same, h.multiplier] at h₃
    have heq : g n z = (dslope F c (F^[n] z) - a) / a := by
      rw [sub_div, div_self h.regular]
      rfl
    rw [heq, norm_div]
    exact div_le_div_of_nonneg_right
      (h₃.trans (mul_le_mul_of_nonneg_left h₁ hC.le)) (norm_nonneg _)
  have hm := Summable.hasProdLocallyUniformlyOn_nat_one_add h.domain hu hg
    (fun n => (h.factor_diff n).continuousOn.sub continuousOn_const)
  have hg' (n : ℕ) (z : ℂ) : 1 + g n z = ratioFactor F c a n z := by
    unfold g
    ring
  simpa only [hg', factorProduct] using hm

end Attractor
end AnalyticOverlaps.Field
