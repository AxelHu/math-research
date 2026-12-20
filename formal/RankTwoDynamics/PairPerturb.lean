import RankTwoDynamics.PairOrbit
import RankTwoDynamics.Nonexpansive
import RankTwoDynamics.Replace

/-! A concrete perturbation and two tests for sharpness. The internal
test detects the conserved difference of the masses at two points. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ ν : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {x y : X}

include op in
theorem two_point_contrast (hd : Measurable D.dim)
    (hx : x ∈ interiorSet D) (hy : y ∈ interiorSet D) :
    point μ x - point μ y - (point ν x - point ν y) ≤ interiorVariation D μ ν := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hf : InteriorTest D (fun z => bit {x} z - bit {y} z) := by
    refine ⟨(measurable_const.indicator (measurableSet_singleton x)).sub
      (measurable_const.indicator (measurableSet_singleton y)), ?_, ?_⟩
    · intro z
      rw [abs_le]
      constructor <;> linarith only [bit_le {x} z, bit_nonneg {x} z, bit_le {y} z, bit_nonneg {y} z]
    intro z hz
    have h₁ : z ∉ ({x} : Set X) := fun he => hz ((show z = x from he).symm ▸ hx)
    have h₂ : z ∉ ({y} : Set X) := fun he => hz ((show z = y from he).symm ▸ hy)
    rw [bit, bit, Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂, sub_zero]
  have hi (ρ : ProbabilityMeasure X) (w : X) : Integrable (bit {w}) (ρ : Measure X) :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have hh := variation_bound D μ ν _ hf
  rw [sub_zero, integral_sub (hi μ _) (hi μ _), integral_sub (hi ν _) (hi ν _),
    bit_mass (measurableSet_singleton _), bit_mass (measurableSet_singleton _),
    bit_mass (measurableSet_singleton _), bit_mass (measurableSet_singleton _)] at hh
  exact (le_abs_self _).trans hh

include op in
theorem pair_perturbation (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hc : (x,y) ∈ crossings X) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    ∃ μ ν : ProbabilityMeasure X, internal D μ = 1 ∧ point μ x = 1 ∧ point μ y = 0 ∧
      internal D ν = 1 ∧ point ν x = 1-u ∧ point ν y = u ∧ tv μ ν = u := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hx := (data D h hc).1
  have hy := (data D h hc).2.1
  have hne : x ≠ y := fun he => hc (Or.inl he.le)
  let ρ : ProbabilityMeasure X := ⟨Measure.dirac x, inferInstance⟩
  have hi : internal D ρ = 1 := by
    change (Measure.dirac x).real (interiorSet D) = 1
    simp [measureReal_def, Measure.dirac_apply' _ (interior_measurable D hd), hx]
  have ha : point ρ x = 1 := by
    change (Measure.dirac x).real {x} = 1
    simp [measureReal_def]
  have hb : point ρ y = 0 := by
    change (Measure.dirac x).real {y} = 0
    simp [measureReal_def, hne]
  obtain ⟨ξ,hξ⟩ := replace_exists ρ D hd x y (show 0 ≤ 1-u by linarith only [hu']) hu
    (by linarith only [hi])
  obtain ⟨h₁,h₂⟩ := replace_points ρ ξ D op hd hx hy hne hξ
  have h₃ := replace_internal ρ ξ D hd hx hy hξ
  refine ⟨ρ, ξ, hi, ha, hb, by linarith only [h₃], h₁, h₂, le_antisymm ?_ ?_⟩
  · exact tv_le (replace_close ρ ξ D op hd hx hy hne hξ hu (by linarith only [ha,hu])
      (by linarith only [hb]) (by linarith only [ha,hb,hu]))
  have hh := (le_abs_self _).trans (event_le_tv ρ ξ (measurableSet_singleton x))
  change point ρ x - point ξ x ≤ _ at hh
  linarith only [ha, h₁, hh]

theorem point_antitone (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hx : x ∈ interiorSet D) : Antitone (fun n => point (op.iterate μ n) x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [op.iterate_succ, point_step _ D op hd h hx]
  exact mul_le_of_le_one_right (point_nonneg _ _) (by linarith only [point_le (op.iterate μ n) D hx])

end LinearRate.RankTwo
