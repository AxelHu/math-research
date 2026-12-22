import EntropySubgroups.Heat.Series

/-!
# Positive finite mixtures of wrapped Gaussian densities

Periodicity and continuity of the weighted sums do not require a
probability law. Strictly positive probability weights ensure that the
score is defined by division by a positive number at every observation.
-/

noncomputable section

open Finset Real

namespace EntropySubgroups.Heat

variable {Ω : Type*} [Fintype Ω]
variable (w Y : Ω → ℝ)

private theorem mix_continuous {A : ℝ → ℝ → ℝ}
    (ha : Continuous (fun z : ℝ × ℝ => A z.1 z.2)) :
    Continuous (fun z : ℝ × ℝ => ∑ i, w i * A z.1 (z.2 - Y i)) := by
  refine continuous_finset_sum _ fun i _ => continuous_const.mul ?_
  have h := ha.comp (show Continuous (fun z : ℝ × ℝ => (z.1, z.2 - Y i)) by fun_prop)
  simpa only [Function.comp_def] using h

private theorem mix_periodic {A : ℝ → ℝ} (ha : Function.Periodic A 1) :
    Function.Periodic (fun x => ∑ i, w i * A (x - Y i)) 1 := by
  intro x
  refine sum_congr rfl fun i _ => ?_
  rw [show x + 1 - Y i = x - Y i + 1 by ring, ha]

theorem p_joint_continuous : Continuous (fun z : ℝ × ℝ => p w Y z.1 z.2) :=
  mix_continuous w Y (A := k) k_joint_continuous

theorem p₁_joint_continuous : Continuous (fun z : ℝ × ℝ => p₁ w Y z.1 z.2) :=
  mix_continuous w Y (A := k₁) k₁_joint_continuous

theorem p₂_joint_continuous : Continuous (fun z : ℝ × ℝ => p₂ w Y z.1 z.2) :=
  mix_continuous w Y (A := k₂) k₂_joint_continuous

theorem p_continuous (t : ℝ) : Continuous (p w Y t) := by
  have h := (p_joint_continuous w Y).comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem p₁_continuous (t : ℝ) : Continuous (p₁ w Y t) := by
  have h := (p₁_joint_continuous w Y).comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem p₂_continuous (t : ℝ) : Continuous (p₂ w Y t) := by
  have h := (p₂_joint_continuous w Y).comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem p_periodic (t : ℝ) : Function.Periodic (p w Y t) 1 :=
  mix_periodic w Y (k_periodic t)

theorem p₁_periodic (t : ℝ) : Function.Periodic (p₁ w Y t) 1 :=
  mix_periodic w Y (k₁_periodic t)

theorem p₂_periodic (t : ℝ) : Function.Periodic (p₂ w Y t) 1 :=
  mix_periodic w Y (k₂_periodic t)

theorem c_periodic (t : ℝ) : Function.Periodic (c w Y t) 1 := by
  intro x
  unfold c
  rw [p_periodic w Y t, p₁_periodic w Y t]

variable (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
include hw hs

theorem p_pos (t x : ℝ) : 0 < p w Y t x := by
  have hu : (univ : Finset Ω).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hs
    exact zero_ne_one hs
  exact sum_pos (fun i _ => mul_pos (hw i) (k_pos t _)) hu

theorem c_joint_continuous : Continuous (fun z : ℝ × ℝ => c w Y z.1 z.2) :=
  (p₁_joint_continuous w Y).div (p_joint_continuous w Y)
    (fun z => (p_pos w Y hw hs z.1 z.2).ne')

theorem c_continuous (t : ℝ) : Continuous (c w Y t) :=
  (p₁_continuous w Y t).div (p_continuous w Y t) (fun x => (p_pos w Y hw hs t x).ne')

theorem c_mul_p (t x : ℝ) :
    c w Y t x * p w Y t x = p₁ w Y t x :=
  div_mul_cancel₀ _ (p_pos w Y hw hs t x).ne'

/-- The numerator at a single observation as a sum over its real lifts. -/
theorem c_mul_p_series (t x : ℝ) :
    c w Y t x * p w Y t x =
      ∑ i, w i * ∑' n : ℤ, line t (x - Y i + n) * (-(exp t * (x - Y i + n))) :=
  c_mul_p w Y hw hs t x

end EntropySubgroups.Heat
