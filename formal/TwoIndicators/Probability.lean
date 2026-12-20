import TwoIndicators.Atoms

/-!
Sharp constants over actual probability spaces. The set-valued
statements quantify over small spaces, which include Fin 3. The
per-space upper bounds in Reduction are universe-polymorphic.
-/

noncomputable section
namespace TwoIndicators

open Set MeasureTheory

variable {p q l r t A B U V : ℝ}

/-- The parameter R restricts the allowable pair of positive heights. -/
def probabilityScores (p q l r : ℝ) (R : ℝ → ℝ → Prop) : Set ℝ :=
  {v | ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
       ∃ (μ : Measure Ω) (T W : Set Ω) (h g : ℝ),
         IsProbabilityMeasure μ ∧ MeasurableSet T ∧ MeasurableSet W ∧
         0 < h ∧ 0 < g ∧ R h g ∧ 0 < sSup (assignments μ q h g T W) ∧
         v = testedScore μ p q l r h g T W}

theorem probability_witness (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hr : 0 < r) (hs : l+r=1)
    (f : Feasible q A B U V) (hD : disjointCost q A B U V = 1) :
    ∃ (μ : Measure (Fin 3)) (h g : ℝ), IsProbabilityMeasure μ ∧ 0 < h ∧ 0 < g ∧
      (U = V → h = g) ∧ sSup (assignments μ q h g firstTest secondTest) = 1 ∧
      testedScore μ p q l r h g firstTest secondTest =
        mixture p (l^p⁻¹) (r^p⁻¹) A B U V ^ p := by
  obtain ⟨μ,h,g,hμ,hh,hg,he,h₁,h₂,h₃,h₄⟩ := probability_coordinates hpq.pos f
  letI := hμ
  refine ⟨μ,h,g,hμ,hh,hg,he,?_,?_⟩
  · rw [disjoint_supremum μ hpq hh.le hg.le first_measurable second_measurable,
      h₁,h₂,h₃,h₄,hD]
  · rw [score_identity μ hpq hl.le hr.le hh.le hg.le first_measurable second_measurable,
      h₁,h₂,h₃,h₄,score_at_unit hpq (weights_arc hpq.pos hl hr hs) f hD]

theorem probability_maximum (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hr : 0 < r) (hs : l+r=1)
    (ht : t ∈ Ioo (0:ℝ) 1)
    (he : ratioAt p q (l^p⁻¹) (r^p⁻¹) t = r^p⁻¹ / l^p⁻¹) :
    IsGreatest (probabilityScores p q l r (fun _ _ => True))
      ((profileAt p q (l^p⁻¹) (r^p⁻¹) t)^p) := by
  constructor
  · have w := weights_arc hpq.pos hl hr hs
    obtain ⟨a,b,u,v,f,h₁,h₂,hm⟩ := peak_attains hpq w ht he
    have hD : disjointCost q a b u v = 1 := by rw [disjointCost,h₁,h₂,max_self]
    obtain ⟨μ,h,g,hμ,hh,hg,_,hc,hv⟩ := probability_witness hpq hl hr hs f hD
    exact ⟨Fin 3,inferInstance,μ,firstTest,secondTest,h,g,hμ,first_measurable,second_measurable,
      hh,hg,trivial,by rw [hc]; norm_num,by rw [hv,hm]⟩
  · rintro _ ⟨Ω,m,μ,T,W,h,g,hμ,hT,hW,hh,hg,_,hD,rfl⟩
    letI := m
    letI := hμ
    exact measurable_upper μ hpq hl hr hs hh hg hT hW hD ht he

theorem probability_equal_maximum (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hr : 0 < r) (hs : l+r=1) :
    IsGreatest (probabilityScores p q l r Eq) (1+(l^p⁻¹+r^p⁻¹-1)^p) := by
  constructor
  · have w := weights_arc hpq.pos hl hr hs
    obtain ⟨a,u,f,h₁,hm⟩ := equal_cost_attains hpq w
    have hD : disjointCost q a a u u = 1 := by rw [disjointCost,add_comm (a^q),max_self,h₁]
    obtain ⟨μ,h,g,hμ,hh,hg,he,hc,hv⟩ := probability_witness hpq hl hr hs f hD
    have hk := sub_pos.mpr (w.sum_gt hpq.lt)
    refine ⟨Fin 3,inferInstance,μ,firstTest,secondTest,h,g,hμ,first_measurable,second_measurable,
      hh,hg,he rfl,by rw [hc]; norm_num,?_⟩
    rw [hv,hm,gauge_pow hpq.pos zero_le_one hk.le,Real.one_rpow]
  · rintro _ ⟨Ω,m,μ,T,W,h,g,hμ,hT,hW,hh,_,rfl,hD,rfl⟩
    letI := m
    letI := hμ
    exact measurable_equal_upper μ hpq hl hr hs hh hT hW hD

end TwoIndicators
