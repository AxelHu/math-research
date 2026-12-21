import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform passage through two real derivatives

Apply the mean value theorem to a difference of two approximants.
A common Lipschitz bound on their derivatives makes the resulting
Cauchy estimate independent of the base point, even on the whole line.
-/

open Filter
open scoped Topology

namespace EntropyIncrements.Gauss

variable {F f g : ℕ → ℝ → ℝ} {A : ℝ → ℝ} {K L : ℝ}

private theorem derivative_cauchy
    (hF : ∀ n t, HasDerivAt (F n) (f n t) t)
    (hl : ∀ n x y, |f n x - f n y| ≤ L * |x - y|)
    (hu : UniformCauchySeqOn F atTop Set.univ) :
    UniformCauchySeqOn f atTop Set.univ := by
  have hL : 0 ≤ L := by
    simpa using (abs_nonneg _).trans (hl 0 1 0)
  rw [Metric.uniformCauchySeqOn_iff] at hu ⊢
  intro ε hε
  let δ := ε / (4 * (L + 1))
  have hδ : 0 < δ := by
    unfold δ
    positivity
  have hsmall : L * δ < ε / 4 := by
    have he : δ * (4 * (L + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hδ]
  -- The two endpoint errors together cost less than ε/2 after division by δ.
  obtain ⟨N, hN⟩ := hu (ε * δ / 4) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn x _
  have hdiff (t : ℝ) : HasDerivAt (F m - F n) (f m t - f n t) t :=
    (hF m t).sub (hF n t)
  obtain ⟨y, hy, hs⟩ := exists_hasDerivAt_eq_slope (F m - F n) (f m - f n)
    (show x < x + δ by linarith) (fun t _ => (hdiff t).continuousAt.continuousWithinAt)
    (fun t _ => hdiff t)
  simp only [Pi.sub_apply, add_sub_cancel_left] at hs
  have hdist (z : ℝ) : |F m z - F n z| < ε * δ / 4 := by
    simpa only [Real.dist_eq] using hN m hm n hn z (Set.mem_univ z)
  have hmid : |f m y - f n y| < ε / 2 := by
    rw [hs, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]
    apply (abs_sub _ _).trans_lt
    linarith only [hdist (x + δ), hdist x]
  -- Return from the mean value point to x at a cost below ε/4 for each function.
  have hside (k : ℕ) : |f k x - f k y| < ε / 4 := by
    apply (hl k x y).trans_lt
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hy.2] : y - x ≤ δ) hL).trans_lt hsmall
  rw [Real.dist_eq]
  have hm' := hside m
  have hn' := hside n
  rw [abs_sub_comm] at hn'
  linarith only [abs_sub_le (f m x) (f m y) (f n x),
    abs_sub_le (f m y) (f n y) (f n x), hm', hn', hmid]

/-- A common Lipschitz bound on the first derivatives suffices to pass
from uniform convergence to uniform convergence of the derivatives. -/
theorem uniform_limit_deriv
    (hF : ∀ n t, HasDerivAt (F n) (f n t) t)
    (hl : ∀ n x y, |f n x - f n y| ≤ L * |x - y|)
    (hu : TendstoUniformly F A atTop) :
    ∃ a : ℝ → ℝ, TendstoUniformly f a atTop ∧
      (∀ t, HasDerivAt A (a t) t) ∧ Continuous a := by
  have hc := derivative_cauchy hF hl (tendstoUniformlyOn_univ.mpr hu).uniformCauchySeqOn
  choose a ha using fun x => cauchySeq_tendsto_of_complete (hc.cauchySeq (Set.mem_univ x))
  have huv : TendstoUniformly f a atTop := tendstoUniformlyOn_univ.mp
    (hc.tendstoUniformlyOn_of_tendsto (fun x _ => ha x))
  have hcont (n : ℕ) : Continuous (f n) := by
    have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (hl n 1 0)
    have hLip : LipschitzWith ⟨L, hL⟩ (f n) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simpa only [Real.dist_eq] using hl n x y
    exact hLip.continuous
  exact ⟨a, huv, hasDerivAt_of_tendstoUniformly huv (Eventually.of_forall hF) hu.tendsto_at,
    huv.continuous (Eventually.of_forall hcont).frequently⟩

/-- For a uniformly convergent sequence on the whole real line, uniformly
bounded and uniformly Lipschitz second derivatives give uniform convergence
through order two. The two bounds may have different constants. -/
theorem smooth_limit
    (hF : ∀ n t, HasDerivAt (F n) (f n t) t)
    (hf : ∀ n t, HasDerivAt (f n) (g n t) t)
    (hb : ∀ n x, |g n x| ≤ K)
    (hl : ∀ n x y, |g n x - g n y| ≤ L * |x - y|)
    (hu : TendstoUniformly F A atTop) :
    ∃ a b : ℝ → ℝ, TendstoUniformly f a atTop ∧ TendstoUniformly g b atTop ∧
      (∀ t, HasDerivAt A (a t) t) ∧ (∀ t, HasDerivAt a (b t) t) ∧ Continuous b := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb 0 0)
  have hfLip (n : ℕ) : LipschitzWith ⟨K, hK⟩ (f n) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hf n x).differentiableAt)
    intro x
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, (hf n x).deriv, Real.norm_eq_abs]
    exact hb n x
  have hfl (n : ℕ) (x y : ℝ) : |f n x - f n y| ≤ K * |x - y| := by
    simpa only [Real.dist_eq] using (hfLip n).dist_le_mul x y
  obtain ⟨a, ha, hA, _⟩ := uniform_limit_deriv hF hfl hu
  obtain ⟨b, hb', ha', hc⟩ := uniform_limit_deriv hf hl ha
  exact ⟨a, b, ha, hb', hA, ha', hc⟩

end EntropyIncrements.Gauss
