import CutOverlaps.RareBudget

noncomputable section

/-! The posterior construction needs only an upper
bound for the entropy of the unconditioned natural
word and the sparse absolute variance estimate. -/

open Filter MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary
open Transfer Layout

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {hp : p.Positive}
    {s : A → RatioMark K} {r : ClockRange s} {c : A → Space K} {γ D : ℝ}

theorem AbsoluteRare.sparse (rare : AbsoluteRare hp r c) (norm : normalized s c)
    (zero : rateOf s p ≤ 0) (endpoint : Natural.estimate p s c D)
    (gap : D+γ < actualRate p s c) :
    Sparse p (RatioMark.linear s) c (RatioMark.timeOf s) γ := by
  intro b pb
  refine ⟨capacity p r,?_⟩
  intro η pos small k
  let ε := min (η/8) ((actualRate p s c - (D+γ))/2)
  have pe : 0 < ε := lt_min (by positivity) (half_pos (sub_pos.mpr gap))
  have cheap : 8*ε ≤ η := by
    have h : ε ≤ η/8 := min_le_left _ _
    linarith only [h]
  have high : D+γ+2*ε ≤ actualRate p s c := by
    have h : ε ≤ (actualRate p s c - (D+γ))/2 := min_le_right _ _
    linarith only [h]
  obtain ⟨n,good⟩ := eventually_atTop.1
    ((accurate hp zero c pe).and (endpoint.with_fee pe))
  obtain ⟨t,ht,pn,freq⟩ := rare b pb η pos small (max n k)
  have long : n ≤ t*b := ((le_max_left _ _).trans ht).trans (Nat.le_mul_of_pos_right t pb)
  obtain ⟨d,split⟩ := (mesh s c (t*b)).exists
  obtain ⟨M,room⟩ := eventually_atTop.1 (r.eventually_long pn d)
  obtain ⟨m,big,pm,count⟩ := freq M
  have hd := room m big
  obtain ⟨h,ends⟩ := good _ long
  exact ⟨t,(le_max_right _ _).trans ht,m,pm,pn,canonical hp r norm pn pm hd split,
    h.bounds norm pn pm hd split cheap high ends count⟩

end CutOverlaps.Dictionary

open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Similarity
open Transfer

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A}
    {r : A → ℝ} {U : A → Module.End ℝ (Space K)}
    {c : A → Space K} {D : ℝ}

theorem absolute (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (orthogonal : ∀ a x, ‖U a x‖ = ‖x‖)
    (bounded : ∀ a, ‖c a‖ + r a ≤ 1)
    (zero : rateOf U p = 0)
    (endpoints : Natural.estimate p (RatioMark.maps r U positive small orthogonal) c
      (D*exponent p r))
    (levels : AbsoluteRare hp
      (ClockRange.make (RatioMark.maps r U positive small orthogonal) small) c) :
    rateOf (Affine.letter (parts r U) c) p ≤ D*exponent p r := by
  apply from_sparse hp positive small zero
  intro γ _ gap
  exact levels.sparse bounded (RatioMark.rate_maps p positive small orthogonal zero)
    endpoints gap

end CutOverlaps.Dictionary.Similarity
