import AnalyticSpectrum.Uncross.Feasible
import AnalyticSpectrum.Uncross.Separator

/-! From every finite mixed test to one probability measure for all tests.
The family of objectives may be uncountable. Individual weights may vanish. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} {J : Type*}

/-- Each finite probability mixture permits its own test point. -/
def Mixed (g : J → X → ℝ) (v : J → ℝ) : Prop :=
  ∀ (s : Finset J) (θ : s → ℝ), (∀ i, 0 ≤ θ i) → ∑ i, θ i = 1 →
    ∃ x : X, (∑ i, θ i * g i x) ≤ ∑ i, θ i * v i

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {g : J → X → ℝ} {v : J → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem weighted_minimum [Fintype J] (hg : ∀ i, LowerSemicontinuous (g i))
    {θ : J → ℝ} (hθ : ∀ i, 0 ≤ θ i) :
    ∃ x : X, ∀ y : X, (∑ i, θ i * g i x) ≤ ∑ i, θ i * g i y := by
  have hc : LowerSemicontinuous (fun x => ∑ i, θ i * g i x) := by
    apply lowerSemicontinuous_sum (f := fun i x => θ i * g i x)
    intro i _
    have hmul : Continuous (fun t : ℝ => θ i * t) := continuous_const.mul continuous_id
    exact hmul.comp_lowerSemicontinuous (hg i)
      (fun _ _ h => mul_le_mul_of_nonneg_left h (hθ i))
  obtain ⟨x, _, hx⟩ := LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
    (hc.lowerSemicontinuousOn Set.univ)
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

theorem finite_feasible [Fintype J] (hg : ∀ i, LowerSemicontinuous (g i))
    (hi : ∀ i, Test (g i))
    (hm : ∀ θ : J → ℝ, (∀ i, 0 ≤ θ i) → ∑ i, θ i = 1 →
      ∃ x : X, (∑ i, θ i * g i x) ≤ ∑ i, θ i * v i) : v ∈ upper g := by
  by_contra h
  let x₀ : X := Classical.arbitrary X
  have hs : (upper g).Nonempty := ⟨_, point_upper g x₀⟩
  obtain ⟨θ, hθ, ht, hsep⟩ := probability_separator (upper_convex hi)
    (upper_closed hg hi) hs (fun _ _ => upper_mono) h
  obtain ⟨x, hx⟩ := hm θ hθ ht
  exact (hsep _ (point_upper g x)).not_ge hx

theorem Mixed.feasible (h : Mixed g v) (hg : ∀ i, LowerSemicontinuous (g i))
    (hi : ∀ i, Test (g i)) : v ∈ upper g := by
  apply common_law hg hi
  intro s
  have ha : (fun i : s => v i) ∈ upper (fun i : s => g i) :=
    finite_feasible (fun i => hg i) (fun i => hi i) (h s)
  obtain ⟨μ, hμ⟩ := ha
  exact ⟨μ, fun i hmem => hμ ⟨i, hmem⟩⟩

end AnalyticSpectrum.Uncross
