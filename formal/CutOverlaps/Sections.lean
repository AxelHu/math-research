import CutOverlaps.Localized

/-! Absolute continuity of a family of measures and integration of
a local comparison over a common independent coordinate. The
additive term is paid only on the projection of the event. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CutOverlaps

variable {X Y Z ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def FamilyAC (P : Measure Y) (Q : ι → Measure Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ j E, MeasurableSet E → P.real E ≤ δ → (Q j).real E ≤ ε

variable {P : Measure Y} {Q : ι → Measure Y} [∀ j, IsProbabilityMeasure (Q j)]

theorem FamilyAC.ac (h : FamilyAC P Q) (j : ι) : Q j ≪ P := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hz => ?_
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hne
  have pos : 0 < (Q j).real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨δ,hδ,small⟩ := h _ (half_pos pos)
  have a := small j E hE (by simp [measureReal_def,hz,hδ.le])
  linarith

theorem FamilyAC.bound (h : FamilyAC P Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j E, MeasurableSet E → (Q j).real E ≤ D * P.real E + ε := by
  obtain ⟨δ,hδ,small⟩ := h ε hε
  let D := max 1 (1/δ)
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : 0 ≤ D := le_trans zero_le_one hD
  refine ⟨D,hD,fun j E hE => ?_⟩
  by_cases he : P.real E ≤ δ
  · exact (small j E hE he).trans (le_add_of_nonneg_left
      (mul_nonneg hD' measureReal_nonneg))
  · have one : (Q j).real E ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := Q j) (subset_univ E)
    have a : 1 ≤ D * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
    exact one.trans (a.trans ((mul_le_mul_of_nonneg_left (le_of_not_ge he) hD').trans
      (le_add_of_nonneg_right hε.le)))

theorem integrate_sections {ρ : Measure X} {μ ν : Measure Y}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → Z} (hf : Measurable f)
    {E : Set Z} (hE : MeasurableSet E) {B : Set X} (hB : MeasurableSet B)
    {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (mask : ∀ x y, f (x,y) ∈ E → x ∈ B)
    (localBound : ∀ x, ν.real (Prod.mk x ⁻¹' (f ⁻¹' E)) ≤
      D * μ.real (Prod.mk x ⁻¹' (f ⁻¹' E)) + ε) :
    ((ρ.prod ν).map f).real E ≤ D * ((ρ.prod μ).map f).real E + ε * ρ.real B := by
  have b : (ρ.prod ν) (f ⁻¹' E) ≤
      ENNReal.ofReal D * (ρ.prod μ) (f ⁻¹' E) + ENNReal.ofReal ε * ρ B := by
    rw [Measure.prod_apply (hf hE),Measure.prod_apply (hf hE)]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal D * μ (Prod.mk x ⁻¹' (f ⁻¹' E)) +
            B.indicator (fun _ => ENNReal.ofReal ε) x ∂ρ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx]
          have a := ENNReal.ofReal_le_ofReal (localBound x)
          rw [ENNReal.ofReal_add (mul_nonneg hD measureReal_nonneg) hε,
            ENNReal.ofReal_mul hD,measureReal_def,measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _),
            ENNReal.ofReal_toReal (measure_ne_top _ _)] at a
          exact a
        · have e : Prod.mk x ⁻¹' (f ⁻¹' E) = ∅ :=
            eq_empty_of_forall_notMem fun y hy => hx (mask x y hy)
          rw [e,measure_empty]
          exact bot_le
      _ = _ := by
        rw [lintegral_add_left (measurable_const.mul (measurable_measure_prodMk_left (hf hE))),
          lintegral_const_mul _ (measurable_measure_prodMk_left (hf hE)),
          lintegral_indicator hB,setLIntegral_const]
  have a := ENNReal.toReal_mono (by finiteness) b
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hD,ENNReal.toReal_ofReal hε] at a
  rw [measureReal_def,measureReal_def,Measure.map_apply hf hE,Measure.map_apply hf hE]
  exact a

end CutOverlaps
