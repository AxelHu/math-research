import CutOverlaps.HistoryShiftLedger

/-! Count the starting levels with excessive averaged loss.
Include both end strips in the exceptional set. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Shift
open Cells Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {N J F c m n u v : ℕ} {δ ε : ℝ}
    {X Y W : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ]

theorem exceptional (q : ℕ → ℝ) (pos : 0 < δ) (live : 0 < F) (length : 0 < J)
    (nn : ∀ m, 0 ≤ q m)
    (sum : (∑ m ∈ inside N J F, q m) ≤ F * (ε*N*J)) :
    ∃ bad : Finset ℕ, bad ⊆ Finset.range N ∧ (bad.card:ℝ) ≤ 4*ε/δ*N + J + F ∧
      ∀ m ∈ Finset.range N, m ∉ bad → J ≤ m ∧ m+F ≤ N ∧ q m ≤ δ/4*F*J := by
  let s := inside N J F
  let fee := δ/4*F*J
  let big := s.filter (fun m => fee < q m)
  have sub : s ⊆ Finset.range N := by
    intro m h
    have := (Finset.mem_Ico.mp h).2
    exact Finset.mem_range.mpr (by omega)
  have incl : big ⊆ s := Finset.filter_subset _ _
  have price : (big.card:ℝ) * fee ≤ F * (ε*N*J) := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    refine le_trans (Finset.sum_le_sum (g := q)
      (fun i hi => (Finset.mem_filter.mp hi).2.le)) ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => nn i)).trans sum
  have low : 0 < fee := by unfold fee; positivity
  have card : (big.card:ℝ) ≤ 4*ε/δ*N := by
    apply le_of_mul_le_mul_right _ low
    refine price.trans_eq ?_
    unfold fee
    field_simp
  let ends := Finset.range N \ s
  have strips : ends.card ≤ J+F := by
    rw [show ends = Finset.range N \ s from rfl,Finset.card_sdiff_of_subset sub,
      Finset.card_range,show s = Finset.Ico J (N+1-F) from rfl,Nat.card_Ico]
    omega
  refine ⟨big ∪ ends,Finset.union_subset (incl.trans sub) Finset.sdiff_subset,?_,?_⟩
  · have h : ((big ∪ ends).card:ℝ) ≤ (big.card:ℝ)+(J+F:ℝ) := by
      exact_mod_cast (Finset.card_union_le big ends).trans (Nat.add_le_add_left strips _)
    linarith only [h,card]
  intro m hm good
  have not_big := fun h => good (Finset.mem_union_left ends h)
  have mem : m ∈ s := of_not_not fun h =>
    good (Finset.mem_union_right big (Finset.mem_sdiff.mpr ⟨hm,h⟩))
  obtain ⟨left,right⟩ := Finset.mem_Ico.mp mem
  exact ⟨left,by omega,le_of_not_gt (fun h => not_big (Finset.mem_filter.mpr ⟨mem,h⟩))⟩

end CutOverlaps.History.Shift
