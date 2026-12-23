import CutOverlaps.HistoryRealProjectivePressure
import CutOverlaps.GateGrowthAttractor

/-! Both branches return the same statement on the real interval.
The pressure counts actual restrictions and uses their full-interval
derivative suprema. The upper covering limit is an ordinary limit. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

open Defect Pressure.Covers
open scoped ENNReal
variable [Fintype A] [Nonempty A]

theorem projective (cut : Guard.Arithmetic)
    (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x) (project : Markers.Projective G.map)
    (compact : IsCompact K) (ne : K.Nonempty)
    (eq : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let L := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH L = d ∧ packing L = d ∧ lowerBox L = d ∧ upperBox L = d) ∧
        Tendsto (quotient L) (𝓝[>] 0) (𝓝 (min 1 s)) := by
  obtain ⟨b⟩ := realize an moves project
  let c := b.toBridge.core compact ne eq
  obtain ⟨s,⟨hs,zero⟩,unique⟩ := unique_zero G
  have root := (b.toBridge.zero_iff c an hs).mp zero
  have out := not_not.mp (fun h => b.no_gap c cut ((c.gap_iff b.geo hs root).mpr h))
  let L := (Subtype.val : unitInterval → ℝ) '' K
  have high := upper_box_at_most G K eq ne hs zero
  have lower : ENNReal.ofReal (min 1 s) ≤ dimH L := (out.1.1.symm.trans dimension).le
  have le := lower.trans (dimH_le_lower L)
  refine ⟨s,⟨hs,zero,⟨?_,?_,?_,?_⟩,?_⟩,fun t ht => unique t ⟨ht.1,ht.2.1⟩⟩
  · exact le_antisymm ((dimH_le_lower L).trans ((lower_le_upper L).trans high)) lower
  · exact le_antisymm ((packing_le_upper L).trans high) (lower.trans (dimH_le_packing L))
  · exact le_antisymm ((lower_le_upper L).trans high) le
  · exact le_antisymm high (le.trans (lower_le_upper L))
  exact quotient_limit (ne.image _) (le_min zero_le_one hs) le high

theorem dimensions (cut : Guard.Arithmetic)
    (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (compact : IsCompact K) (ne : K.Nonempty)
    (eq : ∀ z : unitInterval, z ∈ K ↔ ∃ i, ∃ x ∈ K, G.restrict i x = z) :
    ∃! s : ℝ, 0 ≤ s ∧ ZeroPressure G s ∧
      let L := (Subtype.val : unitInterval → ℝ) '' K
      let d := ENNReal.ofReal (min 1 s)
      (dimH L = d ∧ packing L = d ∧ lowerBox L = d ∧ upperBox L = d) ∧
        Tendsto (quotient L) (𝓝[>] 0) (𝓝 (min 1 s)) := by
  by_cases p : Markers.Projective G.map
  · exact projective cut an moves p compact ne eq
  exact GateGrowth.nonprojective an moves p compact ne eq

end CutOverlaps.History.Sets.IntervalCase
