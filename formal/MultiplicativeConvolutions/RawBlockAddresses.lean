import MultiplicativeConvolutions.OriginalMainMeasurable
/-! Grouping into h-blocks preserves exactly the law and the physical point of each raw address. A stopped key in the block alphabet is a genuine (not a union of) raw finite product prefix cylinders. -/
noncomputable section
namespace MultiplicativeConvolutions.RawBlockAddresses
open MeasureTheory Set
open MultiplicativeConvolutions.OriginalBlockAlphabet MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualClockRescaling MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.OriginalLocalCylinderPartition MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.EncodedBlockLaw MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.RepresentativeDiscard MultiplicativeConvolutions.TrueCylinderGeometry
variable {I : Type*} {m : I→ℕ} {E : I→Set ℝ} {h : ℕ}
abbrev Alphabet (m : I→ℕ) (h : ℕ) (i:I):=Fintype.card (Fin h→Fin (m i))
def pack (w:Path m) : Path (Alphabet m h):=fun i=>encodedBlocks (w i)
theorem measurable_pack : Measurable (pack (m:=m) (h:=h)):=measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun n=>
  (measurable_of_finite (blockEquiv (m i) h)).comp (measurable_pi_lambda _ (fun l=>(measurable_pi_apply (n*h+l.val)).comp (measurable_pi_apply i)))))
theorem pack_point [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i)) (hh : 0<h) (w:Path m) :
    point (fun i=>blockedCoding (C i) hh) (pack w)=point C w:=funext fun i=>blocked_code (C i) hh (w i)
theorem pack_law [Fintype I] (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (hh : 0<h) :
    (pathLaw μ).map (pack (h:=h))=pathLaw (fun i=>encodedBlockMeasure h (μ i)):=by
  have hm (i:I) : Measurable (encodedBlocks (m:=m i) (h:=h)):=measurable_pi_lambda _ (fun n=>(measurable_of_finite (blockEquiv (m i) h)).comp
    ((measurable_pi_apply n).comp (measurable_originalBlocks (m:=m i) (h:=h))))
  exact (Measure.pi_map_pi (fun i=>(hm i).aemeasurable)).trans (congrArg Measure.pi (funext (fun i=>encodedBlocks_law hh (μ i))))
theorem exact_raw_prefix (s : ∀ i,Fin (Alphabet m h i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hh : 0<h) (n : ℝ) (w v : Path m) :
    key s ha hA n (pack w)=key s ha hA n (pack v) ↔
      ∀ i j,j<rootCut s ha hA n (pack w) i*h→w i j=v i j := by
  rw [key_eq_iff]
  constructor
  · intro H i j hj
    have hdiv : j/h<rootCut s ha hA n (pack w) i:=(Nat.div_lt_iff_lt_mul hh).2 hj
    have he:=H i (j/h) hdiv
    have hsame:=congrFun ((blockEquiv (m i) h).injective he) (⟨j%h,Nat.mod_lt j hh⟩ : Fin h)
    change w i ((j/h)*h+j%h)=v i ((j/h)*h+j%h) at hsame
    simpa only [Nat.mul_comm (j/h),Nat.div_add_mod] using hsame
  · intro H i j hj
    apply (blockEquiv (m i) h).injective.eq_iff.mpr
    funext l;apply H
    have hh' := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hj)
    exact (Nat.add_lt_add_left l.isLt (j*h)).trans_le (by simpa only [Nat.succ_mul] using hh')
theorem conditional_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) (e : X→Y) (he : Measurable e)
    (A : Set Y) (hA : MeasurableSet A) :
    (condition P (e ⁻¹' A)).map e=condition (P.map e) A:=by
  rw [condition,condition,Measure.map_smul,Measure.map_apply he hA,Measure.restrict_map he hA]
end MultiplicativeConvolutions.RawBlockAddresses
