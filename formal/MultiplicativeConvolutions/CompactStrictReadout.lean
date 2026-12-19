import MultiplicativeConvolutions.HaarUniformDisplacementExclusion

/-! The strict readout condition over all lines supplies the compact
projected observation family used in the original displacement test. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactStrictReadout
open Set Topology
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
open MultiplicativeConvolutions.TransverseProjectionFamily
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (P : Budget (J:=J) C B)

theorem continuous_projectedObservation : Continuous (projectedObservation P.val) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  unfold projectedObservation
  apply continuous_finset_sum
  intro k _
  have hj : Continuous (fun a : J→J→ℝ=>a j) := continuous_apply j
  have hk : Continuous (fun a : J→ℝ=>a k) := continuous_apply k
  exact (hk.comp hj).mul continuous_const

def strictReadout (D : Budget (J:=J) C B→ℝ) : Prop :=
  ∀ z : J→ℝ,(∃ j,0 < |z j|)→
    ∀ R : Budget (J:=J) C B,R.val=projectedObservation P.val (transverse z)→D P-1<D R

theorem exists_compact_transverse_readout_family
    (d r : ℝ) (hd : 0<d) (D : Budget (J:=J) C B→ℝ) (hStrict : strictReadout C B P D)
    (hBound : ∀ z∈boxAnnulus (J:=J) d r, ∃ R : Budget (J:=J) C B,
      R.val=projectedObservation P.val (transverse z)) :
    ∃ K : Set (Budget (J:=J) C B),IsCompact K ∧
      (∀ R∈K,D P-1<D R) ∧ ∀ z∈boxAnnulus (J:=J) d r,
        ∃ R∈K,R.val=projectedObservation P.val (transverse z) := by
  let S := boxAnnulus (J:=J) d r
  let f (z : S) := Classical.choose (hBound z.val z.property)
  have hf (z : S) : (f z).val=projectedObservation P.val (transverse z.val) :=
    Classical.choose_spec (hBound z.val z.property)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (compact_boxAnnulus d r)
  have hT : ContinuousOn (transverse (J:=J)) S := continuousOn_transverse S fun z hz=>by
    obtain ⟨j,h⟩ := hz.2
    exact squareMass_pos z j (hd.trans_le h)
  have hY : Continuous (fun z : S=>transverse z.val) := continuousOn_iff_continuous_restrict.mp hT
  have H : Continuous (fun z : S=>(f z).val) := by
    simp_rw [hf]
    exact (continuous_projectedObservation C B P).comp hY
  have hC : Continuous f := H.subtype_mk (fun z=>(f z).property)
  refine ⟨range f,isCompact_range hC,?_ ,?_⟩
  · rintro R ⟨z,rfl⟩
    obtain ⟨j,hj⟩ := z.property.2
    exact hStrict z.val ⟨j,hd.trans_le hj⟩ (f z) (hf z)
  · intro z hz
    exact ⟨f ⟨z,hz⟩,mem_range_self _,hf ⟨z,hz⟩⟩

end MultiplicativeConvolutions.CompactStrictReadout
