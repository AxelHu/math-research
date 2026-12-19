import AnalyticSpectrum.Uncross.Compact
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! Feasible upper bounds for simultaneous expectation constraints.
Convexity uses actual mixture measures. Closedness follows by projecting
the closed epigraph inequalities along the compact probability coordinate. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {J : Type*}

def mixture (μ ν : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X), by
    constructor
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩

theorem integral_mixture (μ ν : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {f : X → ℝ} (hf : Test f) :
    (∫ x, f x ∂(mixture μ ν ha hb hab : Measure X)) =
      a * (∫ x, f x ∂(μ : Measure X)) + b * ∫ x, f x ∂(ν : Measure X) := by
  have hm := (hf (μ : Measure X)).smul_measure (ENNReal.ofReal_ne_top (r := a))
  have hn := (hf (ν : Measure X)).smul_measure (ENNReal.ofReal_ne_top (r := b))
  change (∫ x, f x ∂(ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X))) = _
  rw [integral_add_measure hm hn, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

def upper (g : J → X → ℝ) : Set (J → ℝ) :=
  {v | ∃ μ : ProbabilityMeasure X, ∀ i, (∫ x, g i x ∂(μ : Measure X)) ≤ v i}

theorem upper_mono {g : J → X → ℝ} {u v : J → ℝ} (hu : u ∈ upper g) (h : u ≤ v) :
    v ∈ upper g := by
  obtain ⟨μ, hμ⟩ := hu
  exact ⟨μ, fun i => (hμ i).trans (h i)⟩

theorem upper_convex {g : J → X → ℝ} (hi : ∀ i, Test (g i)) : Convex ℝ (upper g) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨μ, hμ⟩ := hu
  obtain ⟨ν, hν⟩ := hv
  refine ⟨mixture μ ν ha hb hab, fun i => ?_⟩
  rw [integral_mixture μ ν ha hb hab (hi i)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hμ i) ha) (mul_le_mul_of_nonneg_left (hν i) hb)

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] [Nonempty X]

omit [CompactSpace X] [Nonempty X] in
theorem point_upper (g : J → X → ℝ) (x : X) : (fun i => g i x) ∈ upper g := by
  refine ⟨⟨Measure.dirac x, inferInstance⟩, fun i => ?_⟩
  change (∫ y, g i y ∂Measure.dirac x) ≤ g i x
  rw [integral_dirac]

theorem upper_closed {g : J → X → ℝ} (hg : ∀ i, LowerSemicontinuous (g i))
    (hi : ∀ i, Test (g i)) : IsClosed (upper g) := by
  let A : Set ((J → ℝ) × ProbabilityMeasure X) :=
    ⋂ i, {p | (∫ x, g i x ∂(p.2 : Measure X)) ≤ p.1 i}
  have hA : IsClosed A := by
    apply isClosed_iInter
    intro i
    obtain ⟨z, _, hz⟩ := LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
      ((hg i).lowerSemicontinuousOn Set.univ)
    have hb : ∀ y, g i z ≤ g i y := fun _ => hz (Set.mem_univ _)
    have he := (weak_lsc hb (hg i) (hi i)).isClosed_epigraph
    have hp : Continuous (fun p : (J → ℝ) × ProbabilityMeasure X => (p.2, p.1 i)) :=
      continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)
    have hclosed := he.preimage hp
    exact hclosed
  have hproj : upper g = Prod.fst '' A := by
    ext v
    constructor
    · rintro ⟨μ, hμ⟩
      exact ⟨(v, μ), Set.mem_iInter.mpr hμ, rfl⟩
    · rintro ⟨⟨u, μ⟩, hu, rfl⟩
      exact ⟨μ, Set.mem_iInter.mp hu⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hA

/-- Passage from all finite groups of constraints to all constraints at once.
No countability or uniform integrability hypothesis on the index family is used. -/
theorem common_law {g : J → X → ℝ} {v : J → ℝ} (hg : ∀ i, LowerSemicontinuous (g i))
    (hi : ∀ i, Test (g i))
    (hfin : ∀ s : Finset J, ∃ μ : ProbabilityMeasure X,
      ∀ i ∈ s, (∫ x, g i x ∂(μ : Measure X)) ≤ v i) : v ∈ upper g := by
  let F : J → Set (ProbabilityMeasure X) := fun i =>
    {μ | (∫ x, g i x ∂(μ : Measure X)) ≤ v i}
  have hall : (⋂ i, F i).Nonempty := by
    apply CompactSpace.iInter_nonempty (fun i => integral_sublevel_closed (hg i) (hi i) (v i))
    intro s
    obtain ⟨μ, hμ⟩ := hfin s
    exact ⟨μ, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hμ i)⟩
  obtain ⟨μ, hμ⟩ := hall
  exact ⟨μ, Set.mem_iInter.mp hμ⟩

end AnalyticSpectrum.Uncross
