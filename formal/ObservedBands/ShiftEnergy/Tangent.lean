import ObservedBands.ShiftEnergy.Weight

/-! Directional differentiation of a boundedly weighted Fourier
transform of a compactly supported finite measure. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible PeakFlat.LowPassSchwartz
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def multiplier (v x : V) : ℂ := (↑(2*π*⟪x,v⟫):ℂ)*Complex.I
def tangent (f : V → ℂ) (v x : V) := f x * multiplier v x

theorem along (ξ v x : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => phase (ξ+u • v) x)
      (phase (ξ+t • v) x*multiplier v x) t := by
  have h : HasDerivAt (fun u : ℝ => 2*π*⟪x,ξ+u • v⟫) (2*π*⟪x,v⟫) t := by
    simp only [inner_add_right,real_inner_smul_right]
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const ⟪x,v⟫).const_add ⟪x,ξ⟫).const_mul (2*π)
  exact (h.ofReal_comp.mul_const Complex.I).cexp

theorem weighted_along (f : V → ℂ) (ξ v x : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f x*phase (ξ+u • v) x)
      (tangent f v x*phase (ξ+t • v) x) t := by
  convert (along ξ v x t).const_mul (f x) using 1
  unfold tangent
  ring

theorem multiplier_bound (v x : V) : ‖multiplier v x‖ ≤ 2*π*‖x‖*‖v‖ := by
  rw [multiplier,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : 0<2*π),mul_assoc (2*π)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by positivity)

variable [MeasurableSpace V] [BorelSpace V] {ν : Measure V} [IsFiniteMeasure ν]
  {Q : ℝ} {f : V → ℂ}

theorem tangent_integrable (hf : Good ν f) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (v : V) :
    Integrable (tangent f v) ν := by
  have hc : Continuous (multiplier v) := by unfold multiplier; fun_prop
  refine hf.integrable.mul_bdd hc.aestronglyMeasurable (c:=2*π*Q*‖v‖) ?_
  filter_upwards [hs] with x hx
  exact (multiplier_bound v x).trans (by gcongr)

theorem transform_along (hf : Good ν f) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (ξ v : V) (t : ℝ) :
    HasDerivAt (fun u : ℝ => transform ν f (ξ+u • v))
      (transform ν (tangent f v) (ξ+t • v)) t := by
  let F (u : ℝ) (x : V) := f x*phase (ξ+u • v) x
  let D (u : ℝ) (x : V) := tangent f v x*phase (ξ+u • v) x
  have hF (u : ℝ) : Integrable (F u) ν := (hf.modulate _).integrable
  have hD (u : ℝ) : Integrable (D u) ν :=
    (tangent_integrable hf hs v).mul_bdd (phase_measurable _).aestronglyMeasurable
      (Eventually.of_forall fun x => (phase_norm _ x).le)
  have hb : ∀ᵐ x ∂ν, ∀ u ∈ (Set.univ : Set ℝ), ‖D u x‖ ≤ ‖tangent f v x‖ :=
    Eventually.of_forall fun x u _ => by simp only [D,norm_mul,phase_norm,mul_one,le_refl]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (x₀:=t) (s:=Set.univ) univ_mem
    (Eventually.of_forall fun u => (hF u).aestronglyMeasurable) (hF t)
    (hD t).aestronglyMeasurable hb (tangent_integrable hf hs v).norm
    (Eventually.of_forall fun x u _ => weighted_along f ξ v x u)).2

end ShiftEnergy
