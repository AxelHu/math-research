import TwoIndicators.Assignment

/-!
The score on a general finite measure space reduces to the finite
score, without assuming coverage, a nonatomic ambient space, or
positive exclusive masses.
-/

noncomputable section
namespace TwoIndicators

open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable {T U : Set Ω} {p q l r h g t : ℝ}

def testedScore (μ : Measure Ω) (p q l r h g : ℝ) (T U : Set Ω) : ℝ :=
  (rootNumerator μ p l r h g T U ^ q / sSup (assignments μ q h g T U))^((q-1)⁻¹)

theorem score_identity (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hT : MeasurableSet T) (hU : MeasurableSet U) :
    testedScore μ p q l r h g T U =
      score p q (l^p⁻¹) (r^p⁻¹)
        (h^p⁻¹ * μ.real (T \ U)) (g^p⁻¹ * μ.real (U \ T))
        (h^p⁻¹ * μ.real (T ∩ U)) (g^p⁻¹ * μ.real (T ∩ U)) := by
  rw [testedScore,score,numerator_identity μ hpq.pos hl hr hh hg hT hU,
    disjoint_supremum μ hpq hh hg hT hU]

theorem membership_data (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hh : 0 < h) (hg : 0 < g) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hD : 0 < sSup (assignments μ q h g T U)) :
    Data q (h^p⁻¹ * μ.real (T \ U)) (g^p⁻¹ * μ.real (U \ T))
      (h^p⁻¹ * μ.real (T ∩ U)) (g^p⁻¹ * μ.real (T ∩ U)) := by
  have h₁ := Real.rpow_pos_of_pos hh p⁻¹
  have h₂ := Real.rpow_pos_of_pos hg p⁻¹
  rw [disjoint_supremum μ hpq hh.le hg.le hT hU] at hD
  refine ⟨mul_nonneg h₁.le measureReal_nonneg,mul_nonneg h₂.le measureReal_nonneg,?_,hD⟩
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := T ∩ U)) with hz|hz
  · exact Or.inr ⟨by rw [← hz,mul_zero],by rw [← hz,mul_zero]⟩
  · exact Or.inl ⟨mul_pos h₁ hz,mul_pos h₂ hz⟩

theorem measurable_upper (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hr : 0 < r) (hs : l+r = 1)
    (hh : 0 < h) (hg : 0 < g) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hD : 0 < sSup (assignments μ q h g T U))
    (ht : t ∈ Ioo (0:ℝ) 1)
    (he : ratioAt p q (l^p⁻¹) (r^p⁻¹) t = r^p⁻¹ / l^p⁻¹) :
    testedScore μ p q l r h g T U ≤ (profileAt p q (l^p⁻¹) (r^p⁻¹) t)^p := by
  have w := weights_arc hpq.pos hl hr hs
  have f := membership_data μ hpq hh hg hT hU hD
  exact (raw_arbitrary_maximum hpq w ht he).2
    ⟨_,_,_,_,f,score_identity μ hpq hl.le hr.le hh.le hg.le hT hU⟩

theorem measurable_equal_upper (μ : Measure Ω) [IsFiniteMeasure μ] (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hr : 0 < r) (hs : l+r = 1)
    (hh : 0 < h) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hD : 0 < sSup (assignments μ q h h T U)) :
    testedScore μ p q l r h h T U ≤ 1+(l^p⁻¹+r^p⁻¹-1)^p := by
  have w := weights_arc hpq.pos hl hr hs
  have f := membership_data μ hpq hh hh hT hU hD
  exact (raw_equal_maximum hpq w).2
    ⟨_,_,_,f,score_identity μ hpq hl.le hr.le hh.le hh.le hT hU⟩

end TwoIndicators
