import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# A maximal-sum inequality for integrable observables

Let Mₙ be the maximum of zero and all partial sums of length at most n.
The differences Mₙ₊₁ − Mₙ ∘ f have nonnegative integrals and absolute
values bounded by |g|. They eventually equal g at every point where
some partial sum is positive.
-/

namespace TwoLines.ErgodicAverage

noncomputable section

open Set MeasureTheory Filter Topology

variable {X : Type*} {f : X → X} {g : X → ℝ}

def gain (f : X → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | n + 1, x => max 0 (g x + gain f g n (f x))

theorem gain_nonneg (f : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    0 ≤ gain f g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem gain_mono (f : X → X) (g : X → ℝ) (x : X) :
    Monotone (fun n => gain f g n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact gain_nonneg f g 1 x
  | succ n ih =>
    exact max_le_max le_rfl (add_le_add_right (ih (f x)) _)

theorem sum_le_gain (f : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum f g n x ≤ gain f g n x := by
  induction n generalizing x with
  | zero => rw [birkhoffSum_zero, gain]
  | succ n ih =>
    rw [birkhoffSum_succ', gain]
    exact le_max_of_le_right (add_le_add_right (ih (f x)) _)

def increment (f : X → X) (g : X → ℝ) (n : ℕ) (x : X) :=
  gain f g (n+1) x - gain f g n (f x)

theorem increment_bound (f : X → X) (g : X → ℝ) (n : ℕ) (x : X) :
    ‖increment f g n x‖ ≤ ‖g x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le, increment, gain]
  have h₁ := neg_abs_le (g x)
  have h₂ := le_abs_self (g x)
  have h₃ := gain_nonneg f g n (f x)
  constructor
  · exact le_sub_iff_add_le.mpr (le_max_of_le_right (add_le_add_left h₁ _))
  · apply sub_le_iff_le_add.mpr
    exact max_le (add_nonneg (abs_nonneg _) h₃) (add_le_add_left h₂ _)

theorem increment_eventually {x : X} (h : ∃ n, 0 < birkhoffSum f g n x) :
    ∀ᶠ n in atTop, increment f g n x = g x := by
  obtain ⟨k, hk⟩ := h
  filter_upwards [eventually_ge_atTop k] with n hn
  have hp : 0 < gain f g (n+1) x :=
    hk.trans_le ((sum_le_gain _ _ _ _).trans (gain_mono _ _ _ (hn.trans (Nat.le_succ _))))
  rw [gain, lt_max_iff] at hp
  rw [increment, gain, max_eq_right (hp.resolve_left (lt_irrefl _)).le, add_sub_cancel_right]

variable [MeasurableSpace X] {μ : Measure X}

theorem gain_integrable (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) (n : ℕ) :
    Integrable (gain f g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact (integrable_zero X ℝ μ).sup (hg.add (hf.integrable_comp_of_integrable ih))

theorem increment_integral (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) (n : ℕ) :
    0 ≤ ∫ x, increment f g n x ∂μ := by
  have h₁ := gain_integrable hf hg n
  have h₂ := gain_integrable hf hg (n+1)
  have he : (∫ x, (gain f g n ∘ f) x ∂μ) = ∫ x, gain f g n x ∂μ := by
    have h' : Integrable (gain f g n) (μ.map f) := by rwa [hf.map_eq]
    simpa only [hf.map_eq, Function.comp_apply] using
      (integral_map hf.measurable.aemeasurable h'.aestronglyMeasurable).symm
  change 0 ≤ ∫ x, gain f g (n+1) x - (gain f g n ∘ f) x ∂μ
  rw [integral_sub h₂ (hf.integrable_comp_of_integrable h₁), he, sub_nonneg]
  exact integral_mono h₁ h₂ fun x => gain_mono _ _ x (Nat.le_succ _)

theorem mean_nonneg_of_ae_positive (hf : MeasurePreserving f μ μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ∃ n, 0 < birkhoffSum f g n x) : 0 ≤ ∫ x, g x ∂μ := by
  have hi (n : ℕ) : Integrable (increment f g n) μ :=
    (gain_integrable hf hg (n+1)).sub
      (hf.integrable_comp_of_integrable (gain_integrable hf hg n))
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := increment f g) (f := g) (fun x => ‖g x‖)
    (fun n => (hi n).aestronglyMeasurable) hg.norm
    (fun n => ae_of_all _ (increment_bound f g n))
    (h.mono fun _ hx =>
      tendsto_const_nhds.congr' ((increment_eventually hx).mono fun _ he => he.symm))
  exact ge_of_tendsto hlim (Eventually.of_forall (increment_integral hf hg))

end
end TwoLines.ErgodicAverage
