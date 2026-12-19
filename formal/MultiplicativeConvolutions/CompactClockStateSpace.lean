import MultiplicativeConvolutions.ClockHaarDensity
import MultiplicativeConvolutions.ActualStateCylinder

/-! Paper Section 2's compact state space, with a different maximum
length on each arm. The Haar probability is carried by that space. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactClockStateSpace

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open scoped Classical ENNReal BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

def clockInteriorBand (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) : Set (clockGroup s) :=
  {v | ∀ i,0≤delay s i v ∧ delay s i v<B i}

def clockStateSpace (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) : Set (clockGroup s) :=
  closure (clockInteriorBand s B)

def coordinateBox (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) : Set (clockGroup s) :=
  Subtype.val ⁻¹' (Set.univ.pi fun i : I=>Set.Icc (0:ℝ) (B i) ×ˢ (Set.univ : Set (ZMod 2)))

omit [Fintype I] in
theorem isCompact_coordinateBox (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) :
    IsCompact (coordinateBox s B) :=
  (isClosed_clockGroup s).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi fun _=>isCompact_Icc.prod isCompact_univ)

omit [Fintype I] in
theorem isCompact_stateSpace (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) :
    IsCompact (clockStateSpace s B) := by
  have hk := isCompact_coordinateBox s B
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  intro v hv i _
  exact ⟨⟨(hv i).1,(hv i).2.le⟩,trivial⟩

theorem density_zero_off_interiorBand (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (B : I→ℝ) (hB : ∀ i j,clockDuration (s i) j≤B i)
    (v : clockGroup s) (hv : v∉clockInteriorBand s B) : density s p v=0 := by
  unfold density
  by_cases h : ∀ i,0≤delay s i v
  · rw [if_pos h]
    have hnot : ¬∀ i,delay s i v<B i := fun hh=>hv (fun i=>⟨h i,hh i⟩)
    push Not at hnot
    obtain ⟨i,hi⟩ := hnot
    have hz : survive (p i) (clockDuration (s i)) (delay s i v)=0 := by
      unfold survive
      exact Finset.sum_eq_zero fun j _=>if_neg (not_lt.mpr ((hB i j).trans hi))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,ENNReal.ofReal_zero]
  · exact if_neg h

theorem normalized_carried_by_stateSpace (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (B : I→ℝ) (hB : ∀ i j,clockDuration (s i) j≤B i) (μ : Measure (clockGroup s)) :
    ∀ᵐ v ∂normalized s p μ, v∈clockStateSpace s B := by
  apply ae_iff.mpr
  rw [normalized,Measure.smul_apply]
  suffices h : μ.withDensity (density s p) (clockStateSpace s B)ᶜ=0 by
    rw [show {v | v∉clockStateSpace s B}=(clockStateSpace s B)ᶜ from rfl,h,smul_zero]
  rw [withDensity_apply_eq_zero (measurable_density s p)]
  have he : ({v | density s p v≠0} ∩ (clockStateSpace s B)ᶜ)=∅ := by
    ext v
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_empty_iff_false,iff_false]
    rintro ⟨h₁,h₂⟩
    exact h₁ (density_zero_off_interiorBand s p B hB v fun h=>h₂ (subset_closure h))
  rw [he,measure_empty]

end MultiplicativeConvolutions.CompactClockStateSpace
