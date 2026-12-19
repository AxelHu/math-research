import MultiplicativeConvolutions.BlockedFrontExchange

/-! Transfer the actual front-pair involution through the finite
encoding of the complete block alphabet. The active set has positive
mass whenever the two selected original letters have positive mass. -/
noncomputable section
namespace MultiplicativeConvolutions.BlockedSpareCoefficients
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.BlockedFrontExchange
open MultiplicativeConvolutions.SpareInvolutionLaw
open scoped ENNReal

variable {m h : ℕ} [NeZero m] {E : Set ℝ}

abbrev BlockCode (m h : ℕ) := Fin (Fintype.card (Fin h→Fin m))

def decode (j : BlockCode m h) : Fin h→Fin m := (blockEquiv m h).symm j

def encodedFront (a b : Fin m) (hh : 1<h) : Equiv.Perm (BlockCode m h) :=
  (blockEquiv m h).symm.trans ((frontEquiv a b hh).trans (blockEquiv m h))

def encodedSide (a b : Fin m) (hh : 1<h) (j : BlockCode m h) : Bool :=
  isAlternate a b hh (decode j)

def encodedActive (a b : Fin m) (hh : 1<h) : Set (BlockCode m h) :=
  {j | active a b hh (decode j)}

instance (a b : Fin m) (hh : 1<h) (j : BlockCode m h) :
    Decidable (j∈encodedActive a b hh) := by
  change Decidable (active a b hh (decode j))
  infer_instance

def encodedSlope (s : Fin m→ℝ) (j : BlockCode m h) : ℝ := blockSlope s (decode j)

def encodedShift (C : CodingData E m) (j : BlockCode m h) : ℝ := blockShift C (decode j)

omit [NeZero m] in
theorem decode_encodedFront (a b : Fin m) (hh : 1<h) (j : BlockCode m h) :
    decode (encodedFront a b hh j)=frontEquiv a b hh (decode j) := by simp [decode,encodedFront]

omit [NeZero m] in
theorem encodedBlockMeasure_atom (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (j : BlockCode m h) :
    encodedBlockMeasure h μ {j}=(Measure.pi (fun _ : Fin h=>μ)) {decode j} := by
  rw [encodedBlockMeasure,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext w
  exact (blockEquiv m h).apply_eq_iff_eq_symm_apply

omit [NeZero m] in
theorem encodedFront_preserves_atom (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (a b : Fin m) (hh : 1<h) (j : BlockCode m h) :
    encodedBlockMeasure h μ {encodedFront a b hh j}=encodedBlockMeasure h μ {j} := by
  simp only [encodedBlockMeasure_atom,decode_encodedFront]
  exact frontEquiv_preserves_mass μ a b hh (decode j)

theorem encodedFront_preserves_slope (s : Fin m→ℝ)
    (a b : Fin m) (hh : 1<h) (j : BlockCode m h) :
    encodedSlope s (encodedFront a b hh j)=encodedSlope s j := by
  simp only [encodedSlope,decode_encodedFront]
  exact frontEquiv_slope s a b hh (decode j)

theorem encodedFront_shift_gap (C : CodingData E m) (t s : Fin m→ℝ)
    (hC : ∀ i z,(C.S i).map z=t i+s i*z)
    {a b : Fin m} (hab : a≠b) (hh : 1<h) (j : BlockCode m h) :
    encodedShift C (orientedAltern (encodedFront a b hh) (encodedSide a b hh) j)=
      encodedShift C (orientedCanon (encodedFront a b hh) (encodedSide a b hh) j)+
        (if j∈encodedActive a b hh then (t b+s b*t a)-(t a+s a*t b) else 0) := by
  classical
  have H := oriented_block_shift_gap C t s hC hab hh (decode j)
  by_cases hj : encodedSide a b hh j
  · simp only [orientedAltern,orientedCanon,if_pos hj,encodedShift,decode_encodedFront]
    have HJ : isAlternate a b hh (decode j)=true := hj
    simpa only [encodedActive,Set.mem_setOf_eq,HJ,if_true] using H
  · simp only [orientedAltern,orientedCanon,if_neg hj,encodedShift,decode_encodedFront]
    have HJ : ¬ isAlternate a b hh (decode j)=true := hj
    simpa only [encodedActive,Set.mem_setOf_eq,if_neg HJ] using H

omit [NeZero m] in
theorem encoded_active_positive_mass (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (a b : Fin m) (ha : 0<μ {a}) (hb : 0<μ {b}) (hh : 1<h) :
    0<encodedBlockMeasure h μ (encodedActive a b hh) := by
  let w (i : Fin h) := if i=first hh then a else b
  let j := blockEquiv m h w
  have hj : j∈encodedActive a b hh := by
    change active a b hh (decode j)
    left
    simp [decode,j,w,(first_ne_second hh).symm]
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hj))
  rw [encodedBlockMeasure_atom,Measure.pi_singleton]
  have dw : decode j=w := by simp [decode,j]
  rw [dw]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    (fun i _=>by
      by_cases hi : i=first hh
      · simpa only [w,if_pos hi] using (ne_of_gt ha)
      · simpa only [w,if_neg hi] using (ne_of_gt hb)))

end MultiplicativeConvolutions.BlockedSpareCoefficients
