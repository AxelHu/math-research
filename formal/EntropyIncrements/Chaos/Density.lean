import EntropyIncrements.GaussRotate
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Exponentials are total in Gaussian L²

For a vector orthogonal to every real exponential, tilt the Gaussian by
its absolute value and by the sum of the vector and its absolute value.
The resulting finite measures have identical moment generating functions
on the whole line. Uniqueness forces the original vector to vanish.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace EntropyIncrements.Gauss.Chaos

abbrev H := Lp ℝ 2 std

lemma exp_mem (s : ℝ) : MemLp (fun x : ℝ => exp (s * x)) 2 std := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have h : (fun x : ℝ => exp (s * x) ^ 2) = fun x : ℝ => exp ((2 * s) * x) := by
    funext x
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h]
  exact integrable_exp_mul_gaussianReal _

/-- The exponential vector of parameter `s`. -/
def vec (s : ℝ) : H := (exp_mem s).toLp _

lemma vec_ae (s : ℝ) : ⇑(vec s) =ᵐ[std] fun x => exp (s * x) :=
  (exp_mem s).coeFn_toLp

private def weighted (w : ℝ → ℝ) : Measure ℝ :=
  std.withDensity fun x => ENNReal.ofReal (w x)

private lemma finite_weighted {w : ℝ → ℝ} (hw : MemLp w 2 std) :
    IsFiniteMeasure (weighted w) :=
  isFiniteMeasure_withDensity_ofReal (hw.integrable (by norm_num)).2

private lemma weighted_mgf {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (t : ℝ) : mgf id (weighted w) t = ∫ x, w x * exp (t * x) ∂std := by
  unfold mgf weighted
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (by filter_upwards with x using ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, id_eq]

private lemma weighted_domain {w : ℝ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw2 : MemLp w 2 std) : integrableExpSet id (weighted w) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun x : ℝ => exp (t * x)) (weighted w)
  unfold weighted
  rw [integrable_withDensity_iff hw.ennreal_ofReal
    (by filter_upwards with x using ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _)]
  exact (exp_mem t).integrable_mul hw2

private lemma finite_laplace_unique (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : integrableExpSet id μ = Set.univ) (h : mgf id μ = mgf id ν) :
    μ = ν := by
  have h0 := congrFun h 0
  rw [mgf_zero', mgf_zero'] at h0
  have hz : μ = 0 ↔ ν = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff (measure_ne_top μ _),
      ← measureReal_eq_zero_iff (measure_ne_top ν _), h0]
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf' h hz (show z.re ∈ interior (integrableExpSet id μ) by
    simp [hμ])

lemma orthogonal_vec_eq_zero (f : H) (h : ∀ t : ℝ, ⟪vec t, f⟫ = 0) : f = 0 := by
  let v : ℝ → ℝ := fun x => ‖f x‖
  let w : ℝ → ℝ := fun x => v x + f x
  have hm : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hv : Measurable v := hm.norm
  have hw : Measurable w := hv.add hm
  have hv0 : ∀ x, 0 ≤ v x := fun x => norm_nonneg _
  have hw0 : ∀ x, 0 ≤ w x := by
    intro x
    simp only [w, v, Real.norm_eq_abs]
    linarith [neg_le_abs (f x)]
  have hv2 : MemLp v 2 std := (Lp.memLp f).norm
  have hw2 : MemLp w 2 std := hv2.add (Lp.memLp f)
  letI := finite_weighted hv2
  letI := finite_weighted hw2
  have he : weighted w = weighted v := by
    apply finite_laplace_unique _ _ (weighted_domain hw hw0 hw2)
    funext t
    rw [weighted_mgf hw hw0, weighted_mgf hv hv0]
    have ht : (∫ x, f x * exp (t * x) ∂std) = 0 := by
      rw [← h t, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [vec_ae t] with x hx
      rw [hx]
      rfl
    simp only [w, add_mul]
    have hi : Integrable (fun x => v x * exp (t * x)) std :=
      hv2.integrable_mul (exp_mem t)
    have hi' : Integrable (fun x => f x * exp (t * x)) std :=
      (Lp.memLp f).integrable_mul (exp_mem t)
    rw [integral_add hi hi', ht, add_zero]
  unfold weighted at he
  have hae := (withDensity_eq_iff_of_sigmaFinite hw.ennreal_ofReal.aemeasurable
    hv.ennreal_ofReal.aemeasurable).mp he
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℝ 2 std] with x hx hz
  have hx' := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal (hw0 x), ENNReal.toReal_ofReal (hv0 x)] at hx'
  rw [hz]
  change f x = 0
  change v x + f x = v x at hx'
  linarith

/-- Real exponential vectors have dense linear span in standard Gaussian L². -/
theorem dense_vec : Dense (↑(Submodule.span ℝ (Set.range vec)) : Set H) := by
  let V := Submodule.span ℝ (Set.range vec)
  have ho : Vᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro f hf
    apply orthogonal_vec_eq_zero
    intro t
    exact (V.mem_orthogonal f).mp hf (vec t) (Submodule.subset_span (Set.mem_range_self t))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change (↑V.topologicalClosure : Set H) = _
  rw [← V.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]
  rfl

end EntropyIncrements.Gauss.Chaos
