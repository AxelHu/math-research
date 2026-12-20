import TangentChains.ZeroSpan
import TangentChains.ContactCriterion

/-! Domination failure survives deletion to a sublist of at most
d - dim(span Z) - 1 original forms, keeping the original witness. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ} {h : E →ₗ[ℝ] ℝ}

theorem Maximum_sublist (hm : MaximumOn K F R) {s : Finset ι} {T : E → ℝ}
    (hs : MaximumOn K (fun i : s => F i) T) (x : E) (hx : x ∈ K) : T x ≤ R x := by
  obtain ⟨i,hi⟩ := (hs x hx).2
  exact hi.symm.trans_le ((hm _ hx).1 i)

theorem UnboundedRatio.mono (hu : UnboundedRatio K R h) {T : E → ℝ}
    (hle : ∀ x ∈ K, T x ≤ R x) : UnboundedRatio K T h := by
  intro c hc
  obtain ⟨x,hx,he⟩ := hu _ hc
  exact ⟨x,hx,(mul_le_mul_of_nonneg_left (hle _ hx) hc).trans_lt he⟩

theorem maximum_surjection (hm : MaximumOn K F R) {e : κ → ι}
    (he : Function.Surjective e) : MaximumOn K (F ∘ e) R := by
  intro p hp
  obtain ⟨i,hi⟩ := (hm p hp).2
  obtain ⟨j,rfl⟩ := he i
  exact ⟨fun l => (hm p hp).1 _,j,hi⟩

theorem UnboundedRatio.not_domination [Fintype ι] (hu : UnboundedRatio K R h)
    (hm : MaximumOn K F R) (hr : ∀ x ∈ K, 0 ≤ R x) (hh : h ∈ DualFace K R)
    {m : ℕ} (hb : Fintype.card ι ≤ m) : ¬DominationFor K (Fin m) := by
  intro hd
  obtain ⟨p,hp,_⟩ := positive_point hu
  letI : Nonempty ι := ⟨(hm _ hp).2.choose⟩
  have hmn : Fintype.card ι ≤ Fintype.card (Fin m) := by simpa using hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hmn
  obtain ⟨c,hc,ht⟩ := hd _ _ (maximum_surjection hm (Function.invFun_surjective e.injective)) hr h hh
  obtain ⟨x,hx,he⟩ := hu c hc
  exact he.not_ge (ht x hx)

variable [FiniteDimensional ℝ E]

theorem domination_sublist [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    ∃ s : Finset ι, s.Nonempty ∧ s ⊆ live K F R ∧
      s.card + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
      ∃ T : E → ℝ, MaximumOn K (fun i : s => F i) T ∧
        (∀ x ∈ K, 0 ≤ T x ∧ T x ≤ R x) ∧ h ∈ DualFace K T ∧ UnboundedRatio K T h := by
  obtain ⟨s,hs,hy,hw⟩ := minimal_cover _ _ _ (live_cover hc hm hr hh)
  have hp := positive_point hu
  obtain ⟨x,hx,hx'⟩ := hp
  obtain ⟨i,_⟩ := hy x ⟨hx,hx'⟩
  letI : Nonempty s := ⟨i⟩
  let G (j : s) := F j
  obtain ⟨z,hz,he⟩ := positive_pivots (F := G) (positive_operations hc h) hy hw
  have hz' (x : E) (hx : x ∈ zeros K R) (j : s) : G j x = 0 :=
    (Finset.mem_filter.mp (hs j.property)).2 x hx
  have hb (x : E) (hx : x ∈ K) (j : s) :
      G j x * h (z j) ≤ |h (z j)| * R x := by
    rw [abs_of_pos (hz j).2,mul_comm]
    exact mul_le_mul_of_nonneg_left ((hm x hx).1 j) (hz j).2.le
  have hcard := Columns.rank (F := G) (z := z) he hu
    (fun p (hp : p ∈ zeros K R) => (hh _ hp.1).2 hp.2) hz' hb
  obtain ⟨T,hT⟩ := maximum_exists K G
  have hg : PositiveCover K G h := fun _ hp he' => hy _ ⟨hp,he'⟩
  have hn : h ∈ DualPos K := fun _ hp => (hh _ hp).1
  have ht := cover_nonnegative hc hn (positive_point hu) hg hT
  have hle := Maximum_sublist (s := s) hm hT
  refine ⟨s,⟨i,i.property⟩,hs,by simpa using hcard,T,hT,fun p hp => ⟨ht p hp,hle p hp⟩,
    ?_,hu.mono hle⟩
  intro p hp
  exact ⟨hn _ hp,fun hz => hg.vanish hn hp fun j => ((hT _ hp).1 j).trans_eq hz⟩

theorem domination_cutoff [Finite ι] (hc : ConeHyp K)
    (hd : DominationFor K (Fin (Module.finrank ℝ E - 2))) : DominationFor K ι := by
  letI := Fintype.ofFinite ι
  by_contra! hfail
  unfold DominationFor at hfail
  push Not at hfail
  obtain ⟨F,R,hm,hr,h,hh,hu⟩ := hfail
  obtain ⟨s,_,_,hb,T,hT,ht,hf,hu'⟩ := domination_sublist hc hm hr hh hu
  refine hu'.not_domination hT (fun p hp => (ht _ hp).1) hf ?_ hd
  rw [Fintype.card_coe]
  have hz := zero_dimension hc hm hr hu
  omega

end TangentChains.Reduction
