import AnalyticOverlaps.FieldLie
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Isolating a Taylor coefficient by a real contraction

Only closure under compact-uniform limits is assumed. The convergence
of the rescaled fields, including its uniformity on every compact set,
is proved directly from the factorization of an analytic germ.
-/

noncomputable section
namespace AnalyticOverlaps.Field

open Filter Set Topology

/-- Elements are represented by total functions, read only on Ω. -/
def CompactClosed (Ω : Set ℂ) (G : Space) : Prop :=
  ∀ (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ), (∀ j, F j ∈ G) →
    (∀ K, IsCompact K → K ⊆ Ω → TendstoUniformlyOn F f atTop K) → f ∈ G

/-- Reality at the origin suffices, since the bracket with one lowers
the order of a monomial without changing its complex direction. -/
structure HolomorphicLie (Ω : Set ℂ) (G : Space) : Prop extends LieClosed G where
  analytic : ∀ {f : ℂ → ℂ}, f ∈ G → AnalyticOnNhd ℂ f Ω
  realTrace : ∀ {f : ℂ → ℂ}, f ∈ G → (f 0).im = 0
  closed : CompactClosed Ω G

structure Dilation (G : Space) (a : ℝ) : Prop where
  nonzero : a ≠ 0
  contracting : ‖a‖ < 1
  stable : ∀ {f : ℂ → ℂ}, f ∈ G → (fun z : ℂ => f (a * z)) ∈ G

/-- The rescaling is an actual sequence of fields, before passing to a limit. -/
def rescale (a : ℝ) (n : ℕ) (f : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  (((a : ℂ) ^ j) ^ n)⁻¹ * f ((a : ℂ) ^ j * z)

variable {Ω : Set ℂ} {G : Space} {a : ℝ} {n : ℕ} {f H : ℂ → ℂ}

lemma CompactClosed.congr (hc : CompactClosed Ω G) {g : ℂ → ℂ}
    (hf : f ∈ G) (hfg : EqOn f g Ω) : g ∈ G := by
  apply hc (fun _ => f) g (fun _ => hf)
  intro K _ hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun _ z hz => by simpa [hfg (hK hz)] using hε

lemma Dilation.rescale_mem (ha : Dilation G a) (hf : f ∈ G) (n j : ℕ) :
    rescale a n f j ∈ G := by
  have hp : (fun z : ℂ => f ((a : ℂ) ^ j * z)) ∈ G := by
    induction j with
    | zero => simpa using hf
    | succ j ih => simpa only [pow_succ, mul_assoc] using ha.stable ih
  have heq : rescale a n f j = ((a ^ j) ^ n)⁻¹ •
      (fun z : ℂ => f ((a : ℂ) ^ j * z)) := by
    funext z
    rw [Pi.smul_apply, Complex.real_smul]
    simp [rescale]
  rw [heq]
  exact G.smul_mem _ hp

/-- The same limit holds on any compact set in the plane. The scaled
arguments eventually enter the neighborhood of the given germ. -/
lemma rescale_limit (ha : a ≠ 0) (hac : ‖a‖ < 1)
    (hh : ContinuousAt H 0)
    (hfac : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ n * H z)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (rescale a n f) (fun z => z ^ n * H 0) atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let B := max R 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hbound : ∀ z ∈ K, ‖z‖ ≤ B := fun z hz => (hR z hz).trans (le_max_left _ _)
  have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(a : ℂ)‖ < 1 by simpa using hac)
  have hprod : Tendsto (fun j : ℕ => ‖(a : ℂ) ^ j‖ * B) atTop (𝓝 0) := by
    simpa using hpow.norm.mul_const B
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hn : 0 < B ^ n := pow_pos hB n
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), dist (H 0) (H z) < ε / B ^ n := by
    simpa using (continuousAt_const.dist hh).eventually
      (gt_mem_nhds (show dist (H 0) (H 0) < ε / B ^ n by
        simpa using div_pos hε hn))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp (hfac.and he)
  filter_upwards [hprod.eventually (gt_mem_nhds hδ)] with j hj
  intro z hz
  have harg : (a : ℂ) ^ j * z ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg _)) hj
  have ⟨heq, hdist⟩ := hδs harg
  have han : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hres : rescale a n f j z = z ^ n * H ((a : ℂ) ^ j * z) := by
    rw [rescale, heq, mul_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero n
      (pow_ne_zero j han))]
  rw [hres, dist_eq_norm, ← mul_sub, norm_mul, norm_pow, ← dist_eq_norm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg z) (hbound z hz) n) dist_nonneg)
  rw [mul_comm]
  exact (lt_div_iff₀ hn).mp hdist

lemma HolomorphicLie.initial_term (L : HolomorphicLie Ω G) (ha : Dilation G a)
    (hf : f ∈ G) (hh : AnalyticAt ℂ H 0)
    (hfac : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ n * H z) :
    ∃ c : ℝ, (c : ℂ) = H 0 ∧ c • power n ∈ G := by
  have hterm : (fun z : ℂ => z ^ n * H 0) ∈ G := by
    apply L.closed (rescale a n f) _ (ha.rescale_mem hf n)
    exact fun _ hK _ => rescale_limit ha.nonzero ha.contracting hh.continuousAt hfac hK
  have him : (H 0).im = 0 := L.realTrace (f := fun _ => H 0) (L.coefficient_mem hterm)
  have heq : ((H 0).re : ℂ) = H 0 := by simp [Complex.ext_iff, him]
  refine ⟨(H 0).re, heq, ?_⟩
  convert hterm using 1
  funext z
  rw [Pi.smul_apply, Complex.real_smul, heq, mul_comm]
  rfl

end AnalyticOverlaps.Field
