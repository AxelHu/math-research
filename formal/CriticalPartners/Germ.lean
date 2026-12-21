import CriticalPartners.Threshold
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The finite-order test applies to analytic probabilities of one. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

/-- Entropy of the perturbed bit is analytic at a fair starting point. -/
theorem analytic_bits {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹) :
    AnalyticAt ℝ (fun u => bits (q u)) 0 := by
  have hp : 0 < q 0 := by rw [hq₀]; norm_num
  have hn : 0 < 1 - q 0 := by rw [hq₀]; norm_num
  have hr : AnalyticAt ℝ (fun u => 1 - q u) 0 := analyticAt_const.sub hq
  have h₁ := hq.mul ((hq.inv hp.ne').log (inv_pos.mpr hp))
  have h₂ := hr.mul ((hr.inv hn.ne').log (inv_pos.mpr hn))
  unfold bits binEntropy
  simp only [div_eq_mul_inv]
  exact (h₁.add h₂).mul analyticAt_const

theorem analytic_excess (t : ℝ) {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0)
    (hq₀ : q 0 = 2⁻¹) : AnalyticAt ℝ (fun u => excess t u (q u)) 0 := by
  have h : AnalyticAt ℝ (fun u : ℝ => t + u ^ 2) 0 :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact (h.mul (analytic_bits hq hq₀)).sub analyticAt_const

/-- The sign is the sign of the first nonzero coefficient, or the chosen fallback. -/
def GermSide (f : ℝ → ℝ) (τ s : ℝ) : Prop :=
  (s = τ ∧ ∀ᶠ x in 𝓝 0, f x = 0) ∨
  ∃ (m : ℕ) (g : ℝ → ℝ), AnalyticAt ℝ g 0 ∧ 0 < s * g 0 ∧
    ∀ᶠ x in 𝓝 0, f x = x ^ m * g x

theorem analytic_side {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {τ : ℝ} (hτ : |τ| = 1) :
    ∃ s : ℝ, |s| = 1 ∧ GermSide f τ s := by
  by_cases hs : ∀ᶠ x in 𝓝 0, f x = 0
  · exact ⟨τ, hτ, .inl ⟨rfl, hs⟩⟩
  obtain ⟨m, g, hg, hne, he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hs
  simp only [sub_zero, smul_eq_mul] at he
  rcases hne.lt_or_gt with h | h
  · exact ⟨-1, by norm_num, .inr ⟨m, g, hg, by linarith, he⟩⟩
  · exact ⟨1, by norm_num, .inr ⟨m, g, hg, by linarith, he⟩⟩

/-- The signed perturbation is negligible to every positive algebraic order of the bias. -/
def BelowPowers (u v : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (a : ℝ), 0 < a → ∀ᶠ i in atTop, v i ≤ a * u i ^ m

theorem gain_from_factor {f : ℝ → ℝ} {u v : ℕ → ℝ} {s : ℝ} {m : ℕ}
    {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hs : 0 < s * g 0)
    (he : ∀ᶠ x in 𝓝 0, f x = x ^ m * g x)
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 < u i)
    (hsmall : BelowPowers u v) :
    ∀ᶠ i in atTop, 2 * v i ≤ s * f (u i) := by
  have hlim : Tendsto (fun i => s * g (u i)) atTop (𝓝 (s * g 0)) :=
    tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hu)
  filter_upwards [hp, hu.eventually he,
    hsmall m (s * g 0 / 4) (by linarith),
    hlim.eventually_const_lt (show s * g 0 / 2 < s * g 0 by linarith)] with i hi he' hv hg'
  rw [he']
  have h := mul_le_mul_of_nonneg_right hg'.le (pow_nonneg hi.le m)
  linarith only [hv, h]

/-- A single signed pointwise estimate handles both cases of the analytic test,
including a germ vanishing identically. -/
theorem eventual_signed_rate {q : ℝ → ℝ} {t τ s : ℝ} {u v : ℕ → ℝ}
    (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹) (hτ : |τ| = 1) (hs : |s| = 1)
    (hside : GermSide (fun x => excess t x (q x)) τ s)
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 < u i)
    (hv : ∀ᶠ i in atTop, 0 ≤ v i) (hsmall : BelowPowers u v) :
    ∀ᶠ i in atTop, v i / 2 ≤ s * ((t + u i ^ 2 + τ * v i) * bits (q (u i)) - t) := by
  have hfair : bits (q 0) = 1 := by
    rw [hq₀, bits, binEntropy_two_inv, div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hlim : Tendsto (fun i => bits (q (u i))) atTop (𝓝 1) := by
    have h := (analytic_bits hq hq₀).continuousAt.tendsto.comp hu
    simp only [Function.comp_def, hfair] at h
    exact h
  have hhalf := hlim.eventually_const_lt (show (1 : ℝ) / 2 < 1 by norm_num)
  rcases hside with ⟨rfl, hflat⟩ | ⟨m, g, hg, hs', he⟩
  · have hsq : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    filter_upwards [hu.eventually hflat, hv, hhalf] with i hzero hv' hhalf'
    change excess t (u i) (q (u i)) = 0 at hzero
    rw [show s * ((t + u i ^ 2 + s * v i) * bits (q (u i)) - t) =
      s * excess t (u i) (q (u i)) + s ^ 2 * v i * bits (q (u i)) by unfold excess; ring,
      hzero, hsq]
    linarith only [mul_le_mul_of_nonneg_left hhalf'.le hv']
  · have hgain := gain_from_factor hg hs' he hu hp hsmall
    filter_upwards [hgain, hv, hhalf] with i hg' hv' hhalf'
    change 2 * v i ≤ s * excess t (u i) (q (u i)) at hg'
    have hr : |s * τ * bits (q (u i))| ≤ 1 := by
      rw [abs_mul, abs_mul, hs, hτ, one_mul, one_mul, abs_of_pos (by linarith)]
      exact bits_le_one _
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hv'
    unfold excess at hg'
    linarith only [hg', hl, hv']

end CriticalPartners
