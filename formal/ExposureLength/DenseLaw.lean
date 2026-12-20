import ExposureLength.DenseContact

/-! At every fixed length, exposed-face density gives the same
universal test for uniform margins and for bounded optimal cores. -/

noncomputable section
namespace TangentChains.Length

open Reduction Depth
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {m : ℕ}

theorem dense_iff_stable [Finite ι] (hc : ConeHyp K) (hd : ExposedDense K) :
    DominationFor K ι ↔ StableFor K ι := by
  letI := Fintype.ofFinite ι
  refine ⟨DominationFor.stable,?_⟩
  intro hs F R hm hr v hv
  by_contra! hu
  obtain ⟨p,hp,hne,he⟩ := normal_point hc hm hr (zero_dimension hc hm hr hu)
  obtain ⟨s,_,hcard,_,g,_,T,ht,hn,_,_,_,hfail⟩ :=
    instability_at hc (hd p hp.1 hne) hp he hm hr hv hu
  have hb : Fintype.card (Option s) ≤ Fintype.card ι := by
    rw [Fintype.card_option,Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hb
  exact hfail (hs _ _ (maximum_surjection ht (Function.invFun_surjective e.injective)) hn)

theorem dense_cores_iff [Finite ι] (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)
    (hd : ExposedDense K) : AllMargins K ι ↔ AllBounded K ι :=
  (domination_iff_all hc hk).symm.trans ((dense_iff_stable hc hd).trans
    ((stable_iff_all hc hk).trans all_iff_sizes))

theorem stable_iff_no_defect (hc : ConeHyp K) (hd : ExposedDense K) :
    StableFor K (Fin m) ↔ ¬Defect K m :=
  (dense_iff_stable hc hd).symm.trans (length_criterion hc)

theorem cores_iff_no_defect (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)
    (hd : ExposedDense K) : AllBounded K (Fin m) ↔ ¬Defect K m :=
  (dense_cores_iff hc hk hd).symm.trans (margins_iff_no_defect hc hk)

end TangentChains.Length
