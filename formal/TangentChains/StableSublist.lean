import TangentChains.DropIndex

/-! Sharp universal reduction for stability, with preservation of
the entire dual face. All but one of the new forms are old forms. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem stable_sublist [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (hs : ¬Stable K R) :
    ∃ a ∈ stdSimplex ℝ ι, ∃ s : Finset ι, s ⊆ live K F R ∧
      s.card < Fintype.card ι ∧
      s.card + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
      0 < Module.finrank ℝ (Submodule.span ℝ (zeros K R)) ∧
      ∃ T : E → ℝ, MaximumOn K (adjoin (average F a) fun i : s => F i) T ∧
        (∀ p ∈ K, 0 ≤ T p ∧ T p ≤ R p) ∧ DualFace K T = DualFace K R ∧ ¬Stable K T := by
  obtain ⟨a,ha,hg,hu⟩ := supporting_limit hc hm hr hs
  let g := average F a
  obtain ⟨h,hh,hb⟩ := face_gauge K R
  have hctrl : Controls K R h := hb
  have hratio := hu.unbounded hg hh hctrl
  have hy (x) (hx : x ∈ sectionPos K g h) : ∃ i ∈ live K F R, 0 < F i x :=
    live_cover hc hm hr hh x ⟨hx.1,hx.2.1⟩
  obtain ⟨s,hs,hcov,hw⟩ := minimal_cover _ _ _ hy
  let G (i : s) := F i
  obtain ⟨z,hz,he⟩ := positive_pivots (F := G) (section_operations hc g h) hcov hw
  have hsmall := drop_index (s := s) ha (F := F) (z := z) he (fun i => (hz i).2.2)
  have h0 (p) (hp : p ∈ zeros K R) (i : s) : G i p = 0 :=
    (Finset.mem_filter.mp (hs i.property)).2 p hp
  have hle (p) (hp : p ∈ K) : g p ≤ R p := average_le ha hm hp
  have hcard := adjoin_rank (F := G) (z := z) he hz hu.positive hh hg hratio h0 hle
    (fun p hp i => (hm p hp).1 i)
  obtain ⟨T,ht⟩ := maximum_exists K (adjoin g G)
  obtain ⟨ht',hf⟩ := support_maximum (s := s) hm hg hle hh hcov ht
  have hn (p) (hp : p ∈ K) : 0 ≤ T p := (hg _ hp).1.trans (ht' p hp).1
  have heq := face_eq_of_controls hn (fun p hp => (ht' p hp).2) hf hctrl
  exact ⟨a,ha,s,hs,hsmall,by simpa using hcard,zero_dimension hc hm hr hratio,T,ht,
    fun p hp => ⟨hn p hp,(ht' p hp).2⟩,heq,hu.lower hg ht' heq.ge⟩

theorem stable_cutoff [Finite ι] (hc : ConeHyp K)
    (ht : StableFor K (Fin (Module.finrank ℝ E - 2))) : StableFor K ι := by
  letI := Fintype.ofFinite ι
  intro F R hm hr
  by_contra hs
  obtain ⟨a,_,s,_,_,hs',hz,T,hT,hb,_,hu⟩ := stable_sublist hc hm hr hs
  have hcard : Fintype.card (Option s) ≤ Fintype.card (Fin (Module.finrank ℝ E - 2)) := by
    rw [Fintype.card_option,Fintype.card_coe,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact hu (ht _ _ (maximum_surjection hT (Function.invFun_surjective e.injective))
    fun p hp => (hb p hp).1)

end TangentChains.Reduction
