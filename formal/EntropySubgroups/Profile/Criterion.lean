import EntropySubgroups.Profile.Bounds

/-!
# Exact criterion for convergence to the Gaussian formula

The group, the thresholds and their ordering can all vary. Either
threshold imbalance or separation from every subgroup entropy can
account for the small gap on different parts of the same family.
-/

noncomputable section
open Real Filter
open scoped Topology
namespace EntropySubgroups.Profile

private theorem bounded_gap {c C u v R M : ℝ} (hc : 0 < c) (hC : 0 < C) (hR : 0 ≤ R)
    (hb : |u-v|+R ≤ M) :
    c * exp (-(2*M)) * exp (-C*(exp M)^2) ≤ discount c C u v R := by
  have h₁ : exp (-(2*M)) ≤ exp (-(2*|u-v|)) :=
    exp_le_exp.mpr (by linarith only [hR,hb])
  have h₂ : exp R ≤ exp M := exp_le_exp.mpr (by linarith only [hb,abs_nonneg (u-v)])
  have h₃ : exp (-C*(exp M)^2) ≤ exp (-C*(exp R)^2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (exp_pos R).le h₂ 2)
      (neg_nonpos.mpr hC.le))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc.le) h₃ (exp_pos _).le (by positivity)

private theorem rate_small {ε R : ℝ} (hε : 0 < ε)
    (h : 1+2*exp ((3-log ε)*3202) ≤ R) : rate R < ε := by
  have hx : exp ((3-log ε)*3202) ≤ 1+max 0 ((R-1)/2) := by
    linarith only [h, le_max_right (0:ℝ) ((R-1)/2)]
  have hl := log_le_log (exp_pos _) hx
  rw [log_exp] at hl
  have he : exp (3-log (1+max 0 ((R-1)/2))/3202) ≤ ε :=
    (le_log_iff_exp_le hε).mp (by linarith only [hl])
  unfold rate
  linarith only [he,hε]

/-- In particular, take the filter at infinity on the natural numbers. -/
theorem criterion {ι : Type*} (l : Filter ι) (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : ∀ i, u i ≤ log (Nat.card (G i))) (hw : ∀ i, v i ≤ log (Nat.card (G i))) :
    Tendsto (fun i => gap (G i) (u i) (v i)) l (𝓝 0) ↔
      Tendsto (fun i => |u i-v i| + sep (G i) (max (u i) (v i))) l atTop := by
  constructor
  · intro h
    obtain ⟨c,C,hc,hC,hgap⟩ := gap_lower
    refine tendsto_atTop.mpr fun M => ?_
    have he : 0 < c * exp (-(2*M)) * exp (-C*(exp M)^2) := by positivity
    filter_upwards [h.eventually_lt_const he] with i hi
    by_contra! hb
    exact hi.not_ge ((bounded_gap hc hC (sep_nonneg (G i) _) hb.le).trans
      (hgap (G i) (u i) (v i) (hu i) (hv i) (ht i) (hw i)))
  intro h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let A := -(log ε)/2
  let B := 1+2*exp ((3-log ε)*3202)
  filter_upwards [tendsto_atTop.mp h (A+B)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_pos (gap_pos (G i) (hu i) (hv i) (ht i) (hw i))]
  have hx := gap_upper (G i) (ht i) (hw i)
  rcases le_total A |u i-v i| with ha | ha
  · have he : exp (-(2*|u i-v i|)) ≤ ε := by
      unfold A at ha
      exact (le_log_iff_exp_le hε).mp (by linarith only [ha])
    exact (hx.trans (min_le_left _ _)).trans_lt (by linarith only [he,hε])
  have hb : B ≤ sep (G i) (max (u i) (v i)) := by linarith only [ha,hi]
  exact (hx.trans (min_le_right _ _)).trans_lt (rate_small hε hb)

end EntropySubgroups.Profile
