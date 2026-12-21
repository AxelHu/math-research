import CutOverlaps.FiniteResolution

noncomputable section

/-! The joint tuple can be read from an infinite path.
The finite true posterior pulls back through its reading
map without any independence assumption on the path. -/

open MeasureTheory Set
namespace CutOverlaps.Dictionary.Kernel

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    [m : MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : X → Ω} (mp : MeasurePreserving r μ P)

include mp

omit [IsProbabilityMeasure P] in
theorem transfer (g : Ω → ℝ) : (∫ x, g (r x) ∂μ) = ∫ y, g y ∂P := by
  have h : (∫ y, g y ∂μ.map r) = ∫ x, g (r x) ∂μ :=
    integral_map mp.measurable.aemeasurable
      (Integrable.of_finite (f := g)).aestronglyMeasurable
  rw [mp.map_eq] at h
  exact h.symm

omit [IsProbabilityMeasure P] in
theorem transfer_on (C : Set Ω) (g : Ω → ℝ) :
    (∫ x in r ⁻¹' C, g (r x) ∂μ) = ∫ y in C, g y ∂P := by
  have meas := (Set.toFinite C).measurableSet
  rw [←integral_indicator (mp.measurable meas),←integral_indicator meas,←transfer mp]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : r x ∈ C <;> simp [h])

omit [IsProbabilityMeasure μ] in
theorem integrable (g : Ω → ℝ) : Integrable (fun x => g (r x)) μ :=
  mp.integrable_comp_of_integrable (Integrable.of_finite (f := g))

theorem pull_conditional (D : Cells Ω) (g : Ω → ℝ) :
    (fun x => (sample P (D.atPoint (r x))).mean g) =ᵐ[μ]
      μ[(fun x => g (r x)) | (space D).comap r] := by
  have hm : (space D).comap r ≤ m := by
    rintro _ ⟨A,hA,rfl⟩
    exact mp.measurable (sub D A hA)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable mp g)
    (fun _ _ _ => (integrable mp (fun y => (sample P (D.atPoint y)).mean g)).integrableOn)
    ?_ ?_
  · rintro _ ⟨A,hA,rfl⟩ _
    rw [transfer_on mp A (fun y => (sample P (D.atPoint y)).mean g),transfer_on mp A g]
    exact (setIntegral_congr_ae (sub D A hA)
      (by filter_upwards [conditional D P g] with y hy using fun _ => hy)).trans
        (setIntegral_condExp (sub D) Integrable.of_finite hA)
  have h : Measurable[space D] (fun y => (sample P (D.atPoint y)).mean g) :=
    measurable D (fun _ _ e => congrArg (fun A => (sample P A).mean g) (D.stable e))
  refine Measurable.aestronglyMeasurable ?_
  exact fun U hU => ⟨_,h hU,rfl⟩

theorem pull_posterior (D : Cells Ω) (W : Ω → E) {T : Ω → Finset ℤ} (known : reads D T) :
    Posterior μ (fun x => W (r x)) (fun x => T (r x)) (fun x => draw D P W (r x)) := by
  have hm : (space D).comap r ≤ m := by
    rintro _ ⟨A,hA,rfl⟩
    exact mp.measurable (sub D A hA)
  refine ⟨(space D).comap r,hm,?_,?_⟩
  · intro A
    refine ⟨{y | T y = A},?_,rfl⟩
    intro x y hy
    simp only [mem_setOf_eq,known x y hy]
  intro w
  have eq : ({x | W (r x) = w}).indicator (fun _ => (1:ℝ)) =
      fun x => ({y | W y = w}).indicator (fun _ => (1:ℝ)) (r x) := by
    funext x
    by_cases h : W (r x) = w <;> simp [h]
  simp only [eq,draw,atom]
  exact pull_conditional mp _ _

end CutOverlaps.Dictionary.Kernel
