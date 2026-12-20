import ExposureLength.TiltedContacts

/-! Under the two-form domination test, any failure of domination
produces unstable zeros with no more terms and exactly the same
normal cone, retaining a proper sublist of the original forms. -/

noncomputable section
namespace TangentChains.Depth

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {R : E → ℝ}
    {v : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}

theorem instability_of_ratio [Fintype ι] (hc : ConeHyp K)
    (hd : DominationFor K (Fin 2)) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (hv : v ∈ DualFace K R)
    (hu : UnboundedRatio K R v) :
    ∃ s : Finset ι, s.Nonempty ∧ s.card < Fintype.card ι ∧
      ∃ g ∈ DualFace K R, ∃ T : E → ℝ,
        MaximumOn K (adjoin g fun i : s => F i) T ∧ (∀ p ∈ K, 0 ≤ T p) ∧
        DualFace K T = DualFace K R ∧ ContactLimit K T g ∧ ¬Stable K T := by
  obtain ⟨s,hs,hcard,h,g,x,a⟩ := prepare hc hd hm hr hv hu
  letI : Nonempty s := hs.to_subtype
  obtain ⟨T,ht⟩ := maximum_exists K (adjoin g fun i : s => F i)
  obtain ⟨hn,he⟩ := a.normal_eq ht
  exact ⟨s,hs,hcard,g,a.support.mem,T,ht,hn,he,a.contact hc hd ht,a.unstable hc hd ht⟩

theorem domination_iff_stable [Finite ι] (hc : ConeHyp K) (hd : DominationFor K (Fin 2)) :
    DominationFor K ι ↔ StableFor K ι := by
  letI := Fintype.ofFinite ι
  refine ⟨DominationFor.stable,?_⟩
  intro hs F R hm hr v hv
  by_contra! hu
  obtain ⟨s,_,hcard,g,_,T,ht,hn,_,_,hfail⟩ := instability_of_ratio hc hd hm hr hv hu
  have hb : Fintype.card (Option s) ≤ Fintype.card ι := by
    rw [Fintype.card_option,Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hb
  exact hfail (hs _ _ (maximum_surjection ht (Function.invFun_surjective e.injective)) hn)

theorem two_form_criterion [Fintype ι] (hc : ConeHyp K) (hi : 2 ≤ Fintype.card ι) :
    DominationFor K ι ↔ DominationFor K (Fin 2) ∧ StableFor K ι := by
  refine ⟨fun h => ⟨?_,h.stable⟩,fun h => (domination_iff_stable hc h.1).mpr h.2⟩
  have hb : Fintype.card (Fin 2) ≤ Fintype.card ι := by simpa using hi
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hb
  intro F R hm hr
  exact h _ _ (maximum_surjection hm (Function.invFun_surjective e.injective)) hr

end TangentChains.Depth
