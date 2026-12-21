import CutOverlaps.Simultaneous

/-!
# Shifted histories

Pulling back the history and the tested symbol together commutes
with taking a conditional mean under a measure-preserving map.
-/

noncomputable section
open MeasureTheory MeasurableSpace
namespace CutOverlaps

variable {Ω α : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {T : Ω → Ω} {X : Ω → α}

omit [IsProbabilityMeasure μ] in
lemma pull_set (hT : MeasurePreserving T μ μ) {s : Set Ω} (hs : MeasurableSet s)
    (hf : Integrable f μ) :
    (∫ x in T ⁻¹' s, (f ∘ T) x ∂μ) = ∫ x in s, f x ∂μ := by
  have ha : AEStronglyMeasurable f (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hf.aestronglyMeasurable
  simpa only [hT.map_eq,Function.comp_apply] using
    (setIntegral_map hs ha hT.measurable.aemeasurable).symm

lemma pull_cond (hT : MeasurePreserving T μ μ)
    (hm : m ≤ m₀) (hf : Integrable f μ) :
    μ[f ∘ T | MeasurableSpace.comap T m] =ᵐ[μ] μ[f | m] ∘ T := by
  have sub : MeasurableSpace.comap T m ≤ m₀ := (comap_mono hm).trans
    (measurable_iff_comap_le.mp hT.measurable)
  have mt : Measurable[MeasurableSpace.comap T m,m] T := Measurable.of_comap_le le_rfl
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq sub
    (hT.integrable_comp_of_integrable hf)
    (fun _ _ _ => (hT.integrable_comp_of_integrable integrable_condExp).integrableOn)
    ?_ (stronglyMeasurable_condExp.comp_measurable mt).aestronglyMeasurable
  rintro _ ⟨D,hd,rfl⟩ _
  rw [pull_set hT (hm _ hd) integrable_condExp, pull_set hT (hm _ hd) hf,
    setIntegral_condExp hm hf hd]

abbrev observed (m : MeasurableSpace Ω) (T : Ω → Ω) (i : ℕ) := MeasurableSpace.comap (T^[i]) m

lemma shifted_record (mt : Measurable T) (hm : m ≤ m₀) (inc : m ≤ MeasurableSpace.comap T m)
    (nx : ∀ a, MeasurableSet[MeasurableSpace.comap T m] {x | X x = a})
    (mf : Measurable[m] f) (nn : ∀ x, 0 ≤ f x) :
    Record (observed m T) (fun i => X ∘ T^[i]) (fun i => f ∘ T^[i]) m₀ := by
  refine ⟨monotone_nat_of_le_succ ?_,?_,?_,?_,fun i x => nn _⟩
  · intro i
    simpa only [observed,Function.iterate_succ',comap_comp] using
      (comap_mono (g := T^[i]) inc)
  · intro i
    exact (comap_mono hm).trans (measurable_iff_comap_le.mp (mt.iterate i))
  · intro i a
    rw [observed,Function.iterate_succ',← comap_comp]
    exact ⟨_,nx a,rfl⟩
  · intro i
    exact mf.comp (Measurable.of_comap_le le_rfl)

lemma shifted_comparison (hT : MeasurePreserving T μ μ)
    (hm : m ≤ m₀) (mx : ∀ a, MeasurableSet {x | X x = a}) {p : Ω → α → ℝ}
    (hp : ∀ a, ∀ᵐ x ∂μ, μ[({z | X z = a} : Set Ω).indicator (fun _ => (1:ℝ)) | m] x ≤
        Real.exp (f x) * p x a) (i : ℕ) (a : α) :
    ∀ᵐ x ∂μ, μ[({z | X (T^[i] z) = a} : Set Ω).indicator (fun _ => (1:ℝ)) |
      observed m T i] x ≤ Real.exp (f (T^[i] x)) * p (T^[i] x) a := by
  let g := ({z | X z = a} : Set Ω).indicator (fun _ => (1:ℝ))
  have ig : Integrable g μ := (integrable_const _).indicator (mx a)
  have eq : ({z | X (T^[i] z) = a} : Set Ω).indicator (fun _ => (1:ℝ)) =
      g ∘ T^[i] := by
    funext x
    exact Set.indicator_comp_right (s := {z | X z = a}) (g := fun _ => (1:ℝ)) _
  rw [eq,observed]
  filter_upwards [pull_cond (hT.iterate i) hm ig,
    (hT.iterate i).quasiMeasurePreserving.ae (hp a)] with x e hx
  rw [e]
  exact hx

end CutOverlaps
