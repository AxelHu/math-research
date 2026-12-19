import MultiplicativeConvolutions.ProjectedStationaryLower
import MultiplicativeConvolutions.OriginalIdentityPreservation
import MultiplicativeConvolutions.ProjectedColumnRank

/-! True weighted entropy transfer from finite canonical blocks to the original orthogonal-projection intrinsic rate. All planes share the same vanishing price, while the finite-scale conditioning constants may depend on the selected columns. -/
noncomputable section
namespace MultiplicativeConvolutions.WeightedProjectedRate
open MultiplicativeConvolutions.OriginalIdentityPreservation MultiplicativeConvolutions.ProjectedStationaryLower
open MultiplicativeConvolutions.ArmReadoutSplitting MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.ProjectedColumnRank
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.EntropyDepthBudget
open MultiplicativeConvolutions.IntrinsicPrefixRate
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open Topology
open Filter
open MultiplicativeConvolutions.OriginalFiniteDepthPreservation
open MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.CanonicalRateParameters
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.SignedClockGroup
open MeasureTheory
open MultiplicativeConvolutions.ActualBlockSmallLabelCost
open MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ClockMatrixObservations
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h)

variable {J : Type*} [Fintype J]
def projectedRate (P : J→I→ℝ) (hs : ∀ i j,0 < abs (s i j)) {a : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) : ℝ :=
  intrinsic (fun i=>canonicalCoding (C i) (u i) (v i) hh) (fun i=>encodedBlockMeasure h (μ i))
    (fun i=>observed (s i) (u i) (v i) hh) (fun i=>encodedSlope (h:=h) (s i))
    (fun i=>labelTime (s i) (u i) (v i) hh) (mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh)) ha₀)
    (fun i y=>label_time_min (s i) (u i) (v i) hh (hs i) (ha i) y) (fun i=>blockWeight (μ i) h) H P

include hC huv in
theorem preserve_selected (P : J→I→ℝ) (f : I→Prop) (hi : Function.Injective (matrixLinear (matrixPart P f)))
    (hs : ∀ i j,0 < abs (s i j)) (hp : ∀ i j,0<μ i {j}) {a W : ℝ} (ha₀ : 0<a)
    (ha : ∀ i j,a≤clockDuration (s i) j) (hW : ∀ i j,clockDuration (s i) j≤W)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) [H.IsAddHaarMeasure] :
    (∑ i : Subtype f,lowerDimension (rawLaw (C i) (μ i)))≤projectedRate C μ s u v hh P hs ha₀ ha H+
      pricePerBlock m h/((h:ℝ)*a):=by
  let S := fun i=>canonicalCoding (C i) (u i) (v i) hh
  let G := fun i=>observed (s i) (u i) (v i) hh
  let sm := fun i=>encodedSlope (h:=h) (s i)
  let ρ := fun i=>encodedBlockMeasure h (μ i)
  let p := fun i=>blockWeight (μ i) h
  let e := fun i=>labelTime (s i) (u i) (v i) hh
  let σ (i) (y : Letter (s i) (u i) (v i) hh) := y.val.1
  let bm := fun i j=>encodedShift (C i) (pick (u i) (v i) hh j)
  let B:=originBudget C
  have hB:=original_budget C
  let N:=∑ j,⌈diameterBudget P S j⌉₊
  have hN (j : J) : diameterBudget P S j≤(N:ℝ):=(Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.single_le_sum (fun k _=>Nat.zero_le ⌈diameterBudget P S k⌉₊) (Finset.mem_univ j)))
  have hq := mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hh) : 0<(h:ℝ)) ha₀
  have hE (i y) : (h:ℝ)*a≤e i y := label_time_min (s i) (u i) (v i) hh (hs i) (ha i) y
  have hD := (intrinsic_original_rate S N ρ G sm (fun i j=>blockSlope_ne_zero (s i) (hs i) (decode j)) e σ
    (fun _ _=>rfl) (fun _ _=>rfl) hq (fun i j=>block_time_min (s i) (hs i) (ha i) j) hE
    bm (fun i j x=>canonical_affine (C i) (b i) (s i) (hC i) (u i) (v i) hh j x)
    p (fun i j=>block_weight_positive (μ i) (hp i) j) (fun i=>block_weight_sum (μ i) h)
    (fun i j=>block_measure_weight (μ i) j) H (fun i j=>block_time_max (s i) (hs i) (hW i) j) (⟨P,hN⟩ : Budget (J:=J) S N)).1
  have hc : 0≤pricePerBlock m h := by
    unfold pricePerBlock
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (Finset.sum_nonneg (fun i _=>Nat.cast_nonneg _)) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) h])))
  obtain ⟨L,hL⟩:=stationary_lower C μ b s hC u v huv hh P f hi hs hp ha₀ ha hW H B N hB hN
  exact rate_from_depth (fun i : Subtype f=>fun t=>marginalEntropy (rawLaw (C i) (μ i)) B t) _ _ hq hc
    (fun i _ hlt=>dimension_eventual_bound (rawLaw (C i) (μ i)) B (original_bound (C i) (μ i) B (hB i)) hlt) hD
    (fun t _=>hL t)

include hC huv in
theorem weighted_projected_rate (hs : ∀ i j,0 < abs (s i j)) (hp : ∀ i j,0<μ i {j})
    {a W : ℝ} (ha₀ : 0<a) (ha : ∀ i j,a≤clockDuration (s i) j) (hW : ∀ i j,clockDuration (s i) j≤W)
    (H : Measure (clockGroup (fun i=>encodedSlope (h:=h) (s i)))) [H.IsAddHaarMeasure]
    (V : Submodule ℝ (EuclideanSpace ℝ I)) :
    L (fun i=>lowerDimension (rawLaw (C i) (μ i))) V≤projectedRate C μ s u v hh (readMatrix Vᗮ.starProjection) hs ha₀ ha H+
      pricePerBlock m h/((h:ℝ)*a):=by
  let w:=fun i=>lowerDimension (rawLaw (C i) (μ i))
  let S:=picked w V
  have h' :=preserve_selected C μ b s hC u v huv hh (readMatrix Vᗮ.starProjection) (fun i=>i∈S)
    (independent_part V (fun i=>i∈S) (picked_good w V)) hs hp ha₀ ha hW H
  have eqsum (e : Fintype {i // i∈S}) : (∑ i∈(@Finset.univ {i // i∈S} e),w i.val)=weight w S:=by
    rw [Subsingleton.elim e (Finset.Subtype.fintype S)]
    exact (Finset.sum_subtype S (fun _=>Iff.rfl) w).symm
  apply le_trans _ h'
  apply le_of_eq
  exact (eqsum _).symm
end MultiplicativeConvolutions.WeightedProjectedRate
