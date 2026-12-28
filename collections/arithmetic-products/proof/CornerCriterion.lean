import CornerSmall
import CornerRadial
import CornerGap
import CornerQuarter

/-!
# Critical projection measure in the real slope chart

Two classical inputs are displayed as hypotheses. There is no assumption
about the length of the supercritical slope set or the critical measure
in injective directions. All uses of d are pointwise in the parameter.
-/
noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory

variable (p : Ratio)

/-- Simon and Solomyak, Theorem 1.1, applied to the nine-piece difference
dust at d = 1/9, and expressed in a finite slope chart. -/
def NinthVisibility : Prop := p.d = 1 / 9 → volume p.collisions = 0

/-- Eroğlu, Theorem 2.14, with the two equal endpoint Cantor sets. -/
def IntersectionParameters : Prop :=
  ∀ᵐ t : ℝ, t ∈ p.collisions → p.critical t = 0

theorem zero_directions (e : p.IntersectionParameters) :
    ∀ᵐ t : ℝ, p.critical t = 0 ↔ t ∈ p.collisions := by
  filter_upwards [show ∀ᵐ t : ℝ, t ∈ p.collisions → p.critical t = 0 from e] with t ht
  refine ⟨fun h => Classical.byContradiction fun h' => (p.injective_positive h').ne' h,ht⟩

theorem all_good_iff_null (e : p.IntersectionParameters) :
    (∀ᵐ t : ℝ, 0 < p.critical t) ↔ volume p.collisions = 0 := by
  constructor
  · intro h
    have ha : ∀ᵐ t : ℝ, t ∉ p.collisions := by
      filter_upwards [h,p.zero_directions e] with t ht he
      exact fun hm => ht.ne' (he.mpr hm)
    simpa only [ae_iff,not_not,setOf_mem_eq] using ha
  · intro h
    have ha : ∀ᵐ t : ℝ, t ∉ p.collisions := by
      simpa only [ae_iff,not_not,setOf_mem_eq] using h
    exact ha.mono fun _ ht => p.injective_positive ht

theorem directions_iff (hs : p.NinthVisibility) :
    volume p.collisions = 0 ↔ p.d ≤ 1 / 9 := by
  refine ⟨fun h => le_of_not_gt fun h' => (p.collisions_positive h').ne' h, ?_⟩
  intro h
  rcases h.eq_or_lt with hd|hd
  · exact hs hd
  · exact p.collisions_null hd

theorem classification (hs : p.NinthVisibility) (e : p.IntersectionParameters) :
    (∀ᵐ t : ℝ, 0 < p.critical t) ↔ p.d ≤ 1 / 9 :=
  (p.all_good_iff_null e).trans (p.directions_iff hs)

theorem both_positive (e : p.IntersectionParameters)
    (h : 1 / 9 < p.d) (h' : p.d < 1 / 4) :
    0 < volume {t : ℝ | p.critical t = 0} ∧
    0 < volume {t : ℝ | 0 < p.critical t} := by
  have he : {t : ℝ | p.critical t = 0} =ᵐ[volume] p.collisions := by
    filter_upwards [p.zero_directions e] with t ht
    exact propext ht
  rw [measure_congr he]
  exact ⟨p.collisions_positive h,p.positive_interval h'⟩

theorem quarter_ae_zero (e : p.IntersectionParameters) (hd : p.d = 1 / 4) :
    ∀ᵐ t : ℝ, p.critical t = 0 :=
  (p.zero_directions e).mono fun t ht => ht.mpr (p.every_slope_at_quarter hd t)

end CornerProjection.Ratio
