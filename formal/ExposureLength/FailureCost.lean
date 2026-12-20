import ExposureLength.Anchored
import TangentChains.AdjoinSupport

/-! Reading a bounded-cost defect as a maximum of no more
than the prescribed number of forms, including the final correction. -/

noncomputable section
namespace TangentChains.Length

open Reduction
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {p : E} {m : ℕ}

theorem DefectAt.simultaneous (hc : ConeHyp K) (hpK : p ∈ K) (hd : DefectAt K p m) :
    Simultaneous K p m := by
  obtain ⟨B,n,hs,hout,hmiss,hcard⟩ := hd
  have hn := hs.positive hmiss
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨_,hp⟩ := hs.inherit (tangent_region hc p) (tangent_axis hc p)
  obtain ⟨h,hh,hdet⟩ := strict_axis_form (tangent_region hc p) isClosed_closure
  obtain ⟨y,hy,hy0⟩ := Set.not_subset.mp hout
  have hy' : 0 < h y :=
    lt_of_le_of_ne (hh _ (hs.subset hy)) (fun eq => hy0 ((hdet _ (hs.subset hy)).mp eq.symm))
  obtain ⟨F,h0,hF⟩ := hs.encode
  have hnneg (k : E) (hk : k ∈ K) := exists_nonnegative h0 hF (into_tangent p hk)
  by_cases hx : radial K p ∩ B ⊆ axis (tangent K p)
  · have hcov : PositiveCover K F h := by
      intro k hk hk'
      by_contra! hneg
      have hb := hF _ (into_tangent p hk) hneg
      exact hk'.ne' (zero_axis hh (hx ⟨into_radial p hk,hb⟩))
    exact simultaneous_of_forms hc hpK (hs.subset hy) hh hy' hdet (fun i => h0 _ hp.1 i)
      (fun i => (h0 _ hy i).le) hnneg hcov (by rw [Fintype.card_fin]; omega)
  obtain ⟨L,hL,hpos,x,hxB,hxp,hLx⟩ := residual_cut hc hs hmiss hh ⟨y,hy,hy'⟩
  let A := adjoin L F
  have hcov : PositiveCover K A h := by
    intro k hk hk'
    by_contra! hd'
    have hb := hF _ (into_tangent p hk) (fun i => hd' (some i))
    exact (hpos _ ⟨hk,hb⟩ hk').not_ge (hd' none)
  refine simultaneous_of_forms hc hpK (hs.subset hxB) hh hxp hdet (F := A) ?_ ?_ ?_ hcov ?_
  · intro i
    cases i with
    | none => exact hL
    | some j => exact h0 _ hp.1 j
  · intro i
    cases i with
    | none => exact hLx
    | some j => exact (h0 _ hxB j).le
  · intro k hk
    obtain ⟨i,hi⟩ := hnneg k hk
    exact ⟨some i,hi⟩
  rw [Fintype.card_option,Fintype.card_fin]
  simpa only [extra,if_neg hx] using hcard

theorem missing_implies_failure (hc : ConeHyp K) (hd : Defect K m) :
    ¬DominationFor K (Fin m) := by
  obtain ⟨p,hp,_,hd'⟩ := hd
  exact ((hd'.simultaneous hc hp).anchored hc).failure

end TangentChains.Length
