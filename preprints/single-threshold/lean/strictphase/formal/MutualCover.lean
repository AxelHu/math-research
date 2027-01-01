import SurvivalEstimate
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
namespace FlagRecovery.Barrier
open Finset

open MeasureTheory Filter Topology
open scoped ENNReal

theorem common_part {X : Type*} [MeasurableSpace X]
    {μ ν ξ : Measure X} [IsFiniteMeasure μ] (hm : ξ ≤ μ) (hv : ξ ≤ ν)
    {E : Set X} (hE : ν E ≠ ∞) :
    ξ.real Set.univ ≤ ν.real E + μ.real Eᶜ := by
  calc
    _ = ξ.real (E ∪ Eᶜ) := by rw [Set.union_compl_self]
    _ ≤ ξ.real E + ξ.real Eᶜ := measureReal_union_le _ _
    _ ≤ _ := add_le_add (ENNReal.toReal_mono hE (Measure.le_iff'.mp hv E))
      (ENNReal.toReal_mono (measure_ne_top μ Eᶜ) (Measure.le_iff'.mp hm Eᶜ))

/-- Separation by compact sets yields actual mutual singularity. -/
theorem singular_of_covers {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ ε : ℝ, 0 < ε → ∃ E : Set X, IsCompact E ∧ ν.real E + μ.real Eᶜ ≤ ε) :
    μ ⟂ₘ ν := by
  apply Measure.mutuallySingular_of_disjoint
  intro ξ hm hv
  have hz : ξ.real Set.univ = 0 := by
    by_contra hn
    have hp : 0 < ξ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨E,hE,he⟩ := h _ (half_pos hp)
    have hu := (common_part hm hv (hE.measure_lt_top (μ := ν)).ne).trans he
    linarith
  have hf := ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
    (Measure.le_iff'.mp hm Set.univ)
  have hzero := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff hf).mp hz)
  rw [hzero]
  exact le_rfl

theorem walk_survives_rarely {S I : Type*} [Fintype I] {P : Chain S I}
    {M H : S → ℝ} {D J : ℝ} (w : Walk P H M D J) {b : ℕ} {v : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hv : 0 < v) (s : S) (hs : 0 < H s) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, P.live H n s ≤ ε := by
  have ht := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    ((1 + (b:ℝ)/Walk.price b J v) * (M s + Walk.margin b D J))
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds he))).exists
  exact ⟨n, (w.survival var hv n hn s hs).trans h.le⟩
end FlagRecovery.Barrier
