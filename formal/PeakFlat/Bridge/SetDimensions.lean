import PeakFlat.Bridge.GridOffsets
import PeakFlat.DyadicPackingMeasure

/-! Translation of the actual Hausdorff and countable upper-box-cover
definitions. The sets in the infima need not be measurable. -/

noncomputable section
namespace PeakBridge.Grid
open MeasureTheory Measure Filter Topology PeakFlat.EuclideanGrid PeakFlat.FourierGaugeTranslation
  PeakFlat.DyadicMeshCoverRate PeakFlat.DyadicPackingMeasure PeakFlat.EventualFiniteCovers
  PeakFlat.HausdorffRate
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem cover_image {X : Set V} (c : V) {r : ℝ} (hr : 0<r) (A : Finset (Addr V))
    (hc : X ⊆ finiteCover A (mesh r)) :
    ∃ B : Finset (Addr V), (fun x => x+c) '' X ⊆ finiteCover B (mesh r) ∧
      (B.card:ℝ) ≤ count V * (A.card:ℝ) := by
  classical
  let f (u : Addr V × Carry V) := shift r c u.2 u.1
  let U : Finset (Addr V × Carry V) := A ×ˢ Finset.univ
  refine ⟨U.image f,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (hc hx)
    obtain ⟨e,he⟩ := shift_mesh hr c hx
    exact Set.mem_iUnion₂.mpr ⟨f (z,e),Finset.mem_image_of_mem _
      (Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩),he⟩
  · apply (Nat.cast_le.mpr (Finset.card_image_le (s:=U) (f:=f)) : ((U.image f).card:ℝ) ≤ _).trans
    rw [show U = A ×ˢ (Finset.univ : Finset (Carry V)) from rfl,Finset.card_product,
      Nat.cast_mul,Finset.card_univ,mul_comm]
    exact le_rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem box_rate_image {X : Set V} {s : ℝ} (c : V) (h : HasDyadicBoxRate X s) :
    HasDyadicBoxRate ((fun x => x+c) '' X) s := by
  obtain ⟨C,hC,hX⟩ := h
  refine ⟨count V*C,mul_pos (count_pos _) hC,?_⟩
  filter_upwards [hX] with n hn
  obtain ⟨A,hcov,hcard⟩ := hn
  obtain ⟨B,hB,hbound⟩ := cover_image c (dyadic_pos n) A hcov
  rw [mul_assoc]
  exact ⟨B,hB,hbound.trans (mul_le_mul_of_nonneg_left hcard (count_pos _).le)⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem packing_rate_image {X : Set V} {s : ℝ} (c : V) (h : HasPackingRate X s) :
    HasPackingRate ((fun x => x+c) '' X) s := by
  obtain ⟨hs,T,hcov,hbox⟩ := h
  refine ⟨hs,fun n => (fun x => x+c) '' T n,?_,fun n => box_rate_image c (hbox n)⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hcov hx)
  exact Set.mem_iUnion.mpr ⟨n,x,hn,rfl⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem packing_image (c : V) (X : Set V) : packingDim ((fun x => x+c) '' X)=packingDim X := by
  unfold packingDim
  congr 1
  ext s
  constructor
  · intro hs
    have h := packing_rate_image (-c) (X:=(fun x => x+c) '' X) (s:=s) hs
    rw [Set.image_image] at h
    simpa only [add_neg_cancel_right,Set.image_id'] using h
  · exact packing_rate_image c

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem infimum_translate (ν : Measure V) (c : V) (d : Set V → ℝ)
    (hd : ∀ X, d ((fun x=>x+c) '' X)=d X) (p : ℝ≥0∞ → Prop) :
    sInf (d '' {X | p (ν X)}) = sInf (d '' {X | p (translate ν c X)}) := by
  congr 1
  ext t
  constructor
  · rintro ⟨X,hX,rfl⟩
    refine ⟨(fun x=>x+c) '' X,?_,hd X⟩
    rw [Set.mem_setOf_eq,translate_apply,Set.preimage_image_eq _ (add_left_injective c)]
    exact hX
  · rintro ⟨X,hX,rfl⟩
    refine ⟨(fun x=>x+c) ⁻¹' X,?_,?_⟩
    · rw [Set.mem_setOf_eq,translate_apply] at hX
      exact hX
    · have hs : Function.Surjective (fun x : V => x+c) := (Equiv.addRight c).surjective
      rw [← hd,Set.image_preimage_eq _ hs]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem hausdorff_translate (ν : Measure V) (c : V) :
    hausdorffLowerDim ν = hausdorffLowerDim (translate ν c) ∧
    hausdorffUpperDim ν = hausdorffUpperDim (translate ν c) := by
  have h := infimum_translate ν c (fun X => (dimH X).toReal)
    (fun X => congrArg ENNReal.toReal ((IsometryEquiv.addRight c).isometry.dimH_image X))
  exact ⟨h (fun u => 0 < u),h (fun u => u=1)⟩

theorem packing_translate (ν : Measure V) (c : V) :
    packingLowerDim ν = packingLowerDim (translate ν c) ∧
    packingUpperDim ν = packingUpperDim (translate ν c) := by
  have h := infimum_translate ν c packingDim (packing_image c)
  exact ⟨h (fun u => 0 < u),h (fun u => u=1)⟩

end PeakBridge.Grid
