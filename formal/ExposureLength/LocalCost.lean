import ExposureLength.LengthLaw

/-! The cost bound holds at any point that realizes the whole
normal cone, even if no relative interior is specified. -/

noncomputable section
namespace TangentChains.Length

open Reduction Sections Depth
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {K : Set E} {p : E}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ} {h : E →ₗ[ℝ] ℝ}

theorem local_cost (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ k ∈ K, 0 ≤ R k) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h)
    (hp : p ∈ zeros K R) (he : DualPos (tangent K p) = DualFace K R) :
    ∃ (B : Set E) (n : ℕ), Steps (tangent K p) B n ∧ ¬B ⊆ axis (tangent K p) ∧
      ¬B ⊆ closure (radial K p ∩ B) ∧ n + extra K p B ≤ (live K F R).card ∧
      n + extra K p B + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) <
        Module.finrank ℝ E := by
  obtain ⟨v,hv,hrep⟩ := representatives K R
  have hv' := transfer_ratio hh hu hrep.controls
  obtain ⟨s,_,hs,hbound,T,ht,ht',hvT,huT⟩ := domination_sublist hc hm hr hv hv'
  have hsub : zeros K R ⊆ zeros K T := fun k hk =>
    ⟨hk.1,le_antisymm ((ht' k hk.1).2.trans_eq hk.2) (ht' k hk.1).1⟩
  have he' : DualPos (tangent K p) = DualFace K T := by
    rw [he]
    exact Set.Subset.antisymm (hrep.controls.zero fun k hk => (hvT k hk).2)
      fun f hf k hk => ⟨(hf k hk).1,fun hz => (hf k hk).2 (hsub ⟨hk,hz⟩).2⟩
  obtain ⟨B,n,hn,hout,hmiss,hcard⟩ :=
    defect_at_normal hc ht (fun k hk => (ht' k hk).1) hvT huT (hsub hp) he'
  have hb : n + extra K p B ≤ s.card := by
    simpa only [Fintype.card_coe] using hcard.trans (Finset.card_le_univ _)
  exact ⟨B,n,hn,hout,hmiss,hb.trans (Finset.card_le_card hs),by omega⟩

variable {m : ℕ}

theorem Anchored.defect (hc : ConeHyp K) (h : Anchored K p m) : DefectAt K p m := by
  obtain ⟨F,R,hm,hr,hp,he,v,hv,hu⟩ := h
  obtain ⟨B,n,hs,hout,hmiss,hb⟩ := defect_at_normal hc hm hr hv hu hp he
  refine ⟨B,n,hs,hout,hmiss,hb.trans ?_⟩
  simpa only [Fintype.card_fin] using Finset.card_le_univ (live K F R)

theorem anchored_iff_defect (hc : ConeHyp K) (hp : p ∈ K) :
    Anchored K p m ↔ DefectAt K p m :=
  ⟨Anchored.defect hc,fun hd => (hd.simultaneous hc hp).anchored hc⟩

theorem simultaneous_iff_defect (hc : ConeHyp K) (hp : p ∈ K) :
    Simultaneous K p m ↔ DefectAt K p m :=
  ⟨fun h => (h.anchored hc).defect hc,DefectAt.simultaneous hc hp⟩

theorem Anchored.cutoff (hc : ConeHyp K) (h : Anchored K p m) :
    DefectAt K p (Module.finrank ℝ E - 2) := by
  obtain ⟨F,R,hm,hr,hp,he,v,hv,hu⟩ := h
  obtain ⟨B,n,hs,hout,hmiss,_,hb⟩ := local_cost hc hm hr hv hu hp he
  have hz := zero_dimension hc hm hr hu
  exact ⟨B,n,hs,hout,hmiss,by omega⟩

end TangentChains.Length
