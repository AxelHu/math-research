import EntropyIncrements.IntervalLemma

/-!
# Resolution windows on the closed unit interval

The rational form of the odds update is continuous even at one.
A single comparison with a longer window also controls a shorter
window applied to an intermediate maximizing envelope.
-/

open EntropyIncrements Filter Real
open scoped Topology
noncomputable section

namespace EntropySubgroups.Window

/-- Multiply the odds by `exp r`, retaining the value one at the upper endpoint. -/
def lift (r y : ℝ) := exp r * y / (1 + (exp r - 1) * y)

/-- An upper comparison, with no maximizer needed of the upper curve. -/
def Covers (h : ℝ) (f g : Curve) : Prop :=
  ∀ t u, u ∈ Set.Icc 0 h → lift (2 * min u (h - u)) (f (t + u)) ≤ g t

variable {r s h x y : ℝ} {f g : Curve}

theorem denom_pos (r : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 < 1 + (exp r - 1) * y := by
  rcases hy.1.eq_or_lt with he | hp
  · simp [← he]
  linarith only [hy.2, mul_pos (exp_pos r) hp]

theorem lift_mem (r : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    lift r y ∈ Set.Icc (0:ℝ) 1 := by
  have hd := denom_pos r hy
  refine ⟨div_nonneg (mul_nonneg (exp_pos r).le hy.1) hd.le,
    (div_le_iff₀ hd).mpr ?_⟩
  linarith only [hy.2]

@[simp] theorem lift_zero (y : ℝ) : lift 0 y = y := by simp [lift]

@[simp] theorem lift_zero_right (r : ℝ) : lift r 0 = 0 := by simp [lift]

theorem lift_mono (r : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hxy : x ≤ y) : lift r x ≤ lift r y := by
  unfold lift
  rw [div_le_div_iff₀ (denom_pos r hx) (denom_pos r hy)]
  linarith only [mul_le_mul_of_nonneg_left hxy (exp_pos r).le]

theorem lift_mono_left (hy : y ∈ Set.Icc (0:ℝ) 1) (hrs : r ≤ s) :
    lift r y ≤ lift s y := by
  unfold lift
  rw [div_le_div_iff₀ (denom_pos r hy) (denom_pos s hy)]
  linarith only [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrs)
    (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]

theorem lift_add (r s : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    lift r (lift s y) = lift (r + s) y := by
  apply (div_eq_div_iff (denom_pos r (lift_mem s hy)).ne' (denom_pos (r+s) hy).ne').mpr
  unfold lift
  rw [Real.exp_add]
  have hd := (denom_pos s hy).ne'
  have he := div_mul_cancel₀ (exp s * y) hd
  linarith only [congrArg (fun x : ℝ => exp r * x) he]

/-- Existence of the least covering curve, with an attaining shift at every point. -/
theorem enveloped (hh : 0 ≤ h) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) :
    ∃ g : Curve, (∀ t, g t ∈ Set.Icc (0:ℝ) 1) ∧ Covers h f g ∧
      ∀ t, ∃ u ∈ Set.Icc 0 h, g t = lift (2 * min u (h - u)) (f (t + u)) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      lift (2 * min p.2 (h - p.2)) (f (p.1 + p.2))) := by
    have he : Continuous (fun p : ℝ × ℝ => exp (2 * min p.2 (h - p.2))) :=
      (continuous_const.mul (continuous_snd.min (continuous_const.sub continuous_snd))).rexp
    have hfc : Continuous (fun p : ℝ × ℝ => f (p.1 + p.2)) :=
      f.continuous.comp (continuous_fst.add continuous_snd)
    exact (he.mul hfc).div (continuous_const.add ((he.sub continuous_const).mul hfc))
      (fun _ => (denom_pos _ (hf _)).ne')
  obtain ⟨g, hg⟩ := compact_maximum hh hc
  refine ⟨g, ?_, fun t => (hg t).2, fun t => (hg t).1⟩
  intro t
  obtain ⟨u, _, he⟩ := (hg t).1
  rw [he]
  exact lift_mem _ (hf _)

namespace Covers

theorem shift (hc : Covers h f g) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1)
    (t u : ℝ) (hu : u ∈ Set.Icc 0 h) : f (t + u) ≤ g t := by
  have hp : 0 ≤ 2 * min u (h - u) :=
    mul_nonneg (by norm_num) (le_min hu.1 (sub_nonneg.mpr hu.2))
  exact (lift_zero _).symm.trans_le ((lift_mono_left (hf _) hp).trans (hc t u hu))

theorem dominates (hc : Covers h f g) (hh : 0 ≤ h) (t : ℝ) : f t ≤ g t := by
  simpa only [sub_zero, min_eq_left hh, mul_zero, lift_zero, add_zero] using
    hc t 0 ⟨le_rfl, hh⟩

theorem shorter (hc : Covers h f g) (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1)
    (hr : r ≤ h) : Covers r f g := by
  intro t u hu
  have hm : 2 * min u (r - u) ≤ 2 * min u (h - u) :=
    mul_le_mul_of_nonneg_left (min_le_min le_rfl (sub_le_sub_right hr u)) (by norm_num)
  exact (lift_mono_left (hf _) hm).trans (hc t u ⟨hu.1, hu.2.trans hr⟩)

/-- Passing to an attained intermediate envelope consumes just its own width. -/
theorem after {q : Curve} (hc : Covers h f g)
    (hf : ∀ t, f t ∈ Set.Icc (0:ℝ) 1) (hrs : r + s ≤ h)
    (hq : ∀ t, ∃ v ∈ Set.Icc 0 s, q t = lift (2 * min v (s - v)) (f (t + v))) :
    Covers r q g := by
  intro t u hu
  obtain ⟨v, hv, he⟩ := hq (t + u)
  rw [he, add_assoc, lift_add _ _ (hf _)]
  have hw : u + v ∈ Set.Icc 0 h :=
    ⟨add_nonneg hu.1 hv.1, (add_le_add hu.2 hv.2).trans hrs⟩
  have hm : 2 * min u (r - u) + 2 * min v (s - v) ≤ 2 * min (u + v) (h - (u + v)) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    linarith only [min_le_right u (r - u), min_le_right v (s - v), hrs]
  exact (lift_mono_left (hf _) hm).trans (hc t (u + v) hw)

end Covers
end EntropySubgroups.Window
