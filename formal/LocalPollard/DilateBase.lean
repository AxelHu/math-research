import LocalPollard.Uniform

/-! Change the input scale and extend the test by its maximal value at the right end. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {r h a : ℝ}

def dilate (P : ℝ → ℝ) (r x : ℝ) : ℝ := P (r*x)

def padRight (T : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 2 then T x else 1

theorem dilate_profile (hp : Profile P) (r : ℝ) : Profile (dilate P r) :=
  hp.comp (g := fun x => r*x) (measurable_const.mul measurable_id)

theorem dilate_band (hp : Band P) (hr : 1 ≤ r) : Band (dilate P r) := by
  refine ⟨dilate_profile hp.toProfile r, ?_⟩
  intro x hx
  apply hp.out
  intro hv
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right hv.1 hr0
  exact hx ⟨hx0, (le_mul_of_one_le_left hx0 hr).trans hv.2⟩

theorem padRight_profile (ht : Profile T) : Profile (padRight T) where
  meas := Measurable.ite measurableSet_Iic ht.meas measurable_const
  nn x := by
    unfold padRight
    split
    · exact ht.nn x
    · exact zero_le_one
  top x := by
    unfold padRight
    split
    · exact ht.top x
    · exact le_rfl

private theorem compact_mass {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∉ Icc (0 : ℝ) b, f x = 0) :
    (∫ x, f x) = ∫ x in (0 : ℝ)..b, f x := by
  rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

/-- Dilation on a supported function. No global substitution theorem is needed. -/
private theorem compact_dilate {f : ℝ → ℝ} (hr : 0 < r)
    (hf : ∀ x ∉ Icc (0 : ℝ) 1, f x = 0) :
    r * (∫ x, f (r*x)) = ∫ x, f x := by
  have hs : ∀ x ∉ Icc (0 : ℝ) (1/r), f (r*x) = 0 := by
    intro x hx
    apply hf
    intro hv
    exact hx ⟨nonneg_of_mul_nonneg_right hv.1 hr,
      (le_div_iff₀ hr).mpr ((mul_comm x r).le.trans hv.2)⟩
  rw [compact_mass (div_nonneg zero_le_one hr.le) hs, compact_mass zero_le_one hf]
  simpa only [smul_eq_mul, mul_zero, mul_div_cancel₀ _ hr.ne'] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1/r) f r

theorem dilate_mass (hp : Band P) (hr : 0 < r) :
    r * mass (dilate P r) = mass P :=
  compact_dilate hr hp.out

theorem padRight_triple (hp : Band P) (hq : Band Q) (T : ℝ → ℝ) :
    triple P Q (padRight T) = triple P Q T := by
  unfold triple
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact congrArg (P x * Q y * ·) (if_pos (show x+y ≤ 2 by linarith [hx.2,hy.2]))
    simp only [hq.out y hy, mul_zero, zero_mul]
  simp only [hp.out x hx, zero_mul]

theorem dilate_triple (hp : Band P) (hq : Band Q) (T : ℝ → ℝ) (hr : 0 < r) :
    r^2 * triple (dilate P r) (dilate Q r) (dilate T r) = triple P Q T := by
  unfold triple dilate
  rw [pow_two, mul_assoc, ← integral_const_mul]
  calc
    _ = r * (∫ x, ∫ y, P (r*x) * Q y * T (r*x+y)) := by
      apply congrArg (r * ·)
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [mul_add]
      exact compact_dilate (f := fun y => P (r*x) * Q y * T (r*x+y)) hr
        (fun y hy => by simp only [hq.out y hy, mul_zero, zero_mul])
    _ = _ := compact_dilate (f := fun x => ∫ y, P x * Q y * T (x+y)) hr
      (fun x hx => by simp [hp.out x hx])

/-- The extra part of the right extension is invisible to the two original inputs. -/
theorem dilate_test_triple (hp : Band P) (hq : Band Q) (T : ℝ → ℝ) (hr : 0 < r) :
    r^2 * triple (dilate P r) (dilate Q r) (dilate (padRight T) r) = triple P Q T := by
  rw [dilate_triple hp hq _ hr, padRight_triple hp hq]

end LocalPollard
