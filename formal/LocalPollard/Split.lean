import TerminalDensity.LocalAdd.Transform

/-! Exact splitting of the triple integral into a translated intersection-union
pair and the two complementary residuals. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ}

def rest (P Q : ℝ → ℝ) (t x : ℝ) : ℝ := P x * (1 - Q (x-t))

theorem rest_band (hp : Band P) (hq : Band Q) (t : ℝ) : Band (rest P Q t) := by
  refine ⟨⟨hp.meas.mul (hq.om.meas.comp (measurable_id.sub measurable_const)),
    fun x => mul_nonneg (hp.nn x) (hq.om.nn (x-t)), ?_⟩, ?_⟩
  · exact fun x => (mul_le_of_le_one_right (hp.nn x) (hq.om.top (x-t))).trans (hp.top x)
  · intro x hx
    simp only [rest, hp.out x hx, zero_mul]

theorem meet_add_rest (P Q : ℝ → ℝ) (t : ℝ) : meet P Q t + rest P Q t = P := by
  funext x
  simp only [Pi.add_apply, meet, rest]
  ring

theorem rest_mass (hp : Band P) (hq : Band Q) (t : ℝ) :
    mass (rest P Q t) = mass P - cross P Q t := by
  apply eq_sub_of_add_eq'
  change mass (meet P Q t) + mass (rest P Q t) = mass P
  unfold mass
  rw [← integral_add (Transform.band_meet hp hq t).int (rest_band hp hq t).int]
  change mass (meet P Q t + rest P Q t) = mass P
  rw [meet_add_rest]

/-- Translation invariance suffices here, even without the band hypotheses.
The arguments keep the same interface as the residual mass formula. -/
theorem cross_flip (_hp : Band P) (_hq : Band Q) (t : ℝ) :
    cross Q P (-t) = cross P Q t := by
  change mass (meet Q P (-t)) = mass (meet P Q t)
  unfold mass
  rw [← integral_add_right_eq_self (meet P Q t) t]
  congr 1
  ext y
  simp only [meet, add_sub_cancel_right, sub_neg_eq_add, mul_comm]

/-- The interior margin ensures that none of the displaced residual is clipped. -/
theorem join_rest (hq : Band Q) {h t : ℝ}
    (hin : ∀ x ∉ Icc h (1-h), P x = 0) (ht : |t| ≤ h) :
    Q + (fun y => rest P Q t (y+t)) = join P Q t := by
  funext y
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · simp only [Pi.add_apply, rest, join, indicator_of_mem hy, add_sub_cancel_right,
      mul_comm]
  · have hyt : y+t ∉ Icc h (1-h) := by
      intro hmem
      exact hy ⟨by linarith [hmem.1, (abs_le.mp ht).2],
        by linarith [hmem.2, (abs_le.mp ht).1]⟩
    simp only [Pi.add_apply, rest, join, indicator_of_notMem hy, hq.out y hy,
      hin (y+t) hyt, zero_mul, add_zero]

private theorem split_right {U V : ℝ → ℝ} (hp : Integrable P) (hu : Integrable U)
    (hv : Integrable V) (hr : Profile T) (hs : U + V = Q) :
    triple P Q T = triple P U T + triple P V T := by
  subst Q
  have ha := triple_int hp hu hr
  have hb := triple_int hp hv hr
  have hc := triple_int hp (hu.add hv) hr
  calc
    triple P (U + V) T =
        ∫ z : ℝ × ℝ, P z.1 * (U + V) z.2 * T (z.1+z.2) ∂(volume.prod volume) :=
      (integral_prod _ hc).symm
    _ = _ := by
      simp only [Pi.add_apply, mul_add, add_mul, integral_add ha hb, integral_prod _ ha,
        integral_prod _ hb]
      rfl

/-- Opposite translations and a swap identify the mixed term exactly.
The remaining term is the triple integral of both residuals. -/
theorem split_identity (hp : Band P) (hq : Band Q) (hr : Profile T) {h t : ℝ}
    (hin : ∀ x ∉ Icc h (1-h), P x = 0) (ht : |t| ≤ h) :
    triple P Q T = triple (meet P Q t) (join P Q t) T +
      triple (rest P Q t) (rest Q P (-t)) T := by
  have hu := (Transform.band_meet hp hq t).int
  have hv := (Transform.band_meet hq hp (-t)).int
  have ha := (rest_band hp hq t).int
  have hb := (rest_band hq hp (-t)).int
  have mixed : triple (meet P Q t) (fun y => rest P Q t (y+t)) T =
      triple (rest P Q t) (meet Q P (-t)) T := by
    have shift : meet P Q t = (fun x => meet Q P (-t) (x-t)) := by
      funext x
      simp only [meet, sub_neg_eq_add, sub_add_cancel, mul_comm]
    rw [shift, Transform.triple_shift, triple_swap hv ha hr]
  rw [split_right hu hq.int (ha.comp_add_right t) hr (join_rest hq hin ht), mixed,
    add_assoc, ← split_right ha hv hb hr (meet_add_rest Q P (-t)),
    triple_swap hp.int hq.int hr, split_right hq.int hu ha hr (meet_add_rest P Q t),
    triple_swap hq.int hu hr, triple_swap hq.int ha hr]

end LocalPollard
