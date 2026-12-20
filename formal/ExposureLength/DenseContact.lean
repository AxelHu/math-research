import ExposureLength.DensePrep

/-! Exposed-face density gives strict new contacts. At those
contacts every retained old term is strictly negative. -/

noncomputable section
namespace TangentChains.Length

open Reduction Depth
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {R T : E → ℝ}
    {p x : E} {h g : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}

def StrictContacts (K : Set E) (T : E → ℝ) (g : E →ₗ[ℝ] ℝ)
    (F : ι → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q ∈ DualFace K T,
    ‖LinearMap.toContinuousLinearMap (q-g)‖ < ε ∧
      ∃ k ∈ K, 0 < T k ∧ q k = 0 ∧ g k = T k ∧ ∀ i, F i k < 0

theorem StrictContacts.limit (hc : StrictContacts K T g F) : ContactLimit K T g := by
  intro ε hε
  obtain ⟨q,hq,hn,k,hk,ht,he,hg,_⟩ := hc ε hε
  exact ⟨q,hq,hn,k,hk,ht,he,hg⟩

theorem contact_at [Fintype ι] [Nonempty ι] (a : TiltData K R h g x F)
    (hc : ConeHyp K) (hd : ExposedDenseAt K p) (hp : p ∈ zeros K R)
    (heq : DualPos (tangent K p) = DualFace K R) (hm : MaximumOn K (adjoin g F) T) :
    StrictContacts K T g F := by
  intro ε hε
  obtain ⟨q,hq,hn,y,hy,hpos,h0,hf⟩ := a.near_support hε
  obtain ⟨k,hk,hk',he,hl⟩ := transfer_at hc hd hp heq hy a.normal hpos hq h0 a.zeros hf
  have hg : 0 < g k := by
    rcases (a.support.mem k hk).1.eq_or_lt with hz|ht
    · obtain ⟨i,hi⟩ := a.cover k ⟨hk,hk',hz.symm⟩
      exact (hi.not_ge (hl i).le).elim
    exact ht
  have ht : g k = T k := by
    refine le_antisymm ((hm k hk).1 none) ?_
    obtain ⟨i,hi⟩ := (hm k hk).2
    rw [← hi]
    cases i with
    | none => exact le_rfl
    | some j => exact ((hl j).trans hg).le
  exact ⟨q,(a.normal_eq hm).2.ge hq,hn,k,hk,hg.trans_eq ht,he,ht,hl⟩

theorem instability_at [Fintype ι] (hc : ConeHyp K) (hd : ExposedDenseAt K p)
    (hp : p ∈ zeros K R) (heq : DualPos (tangent K p) = DualFace K R)
    (hm : MaximumOn K F R) (hr : ∀ k ∈ K, 0 ≤ R k)
    (hv : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    ∃ s : Finset ι, s.Nonempty ∧ s.card < Fintype.card ι ∧ s ⊆ live K F R ∧
      ∃ g ∈ DualFace K R, ∃ T : E → ℝ,
        MaximumOn K (adjoin g fun i : s => F i) T ∧ (∀ k ∈ K, 0 ≤ T k) ∧
        zeros K R ⊆ zeros K T ∧ DualFace K T = DualFace K R ∧
        StrictContacts K T g (fun i : s => F i) ∧ ¬Stable K T := by
  obtain ⟨s,hs,hcard,v,g,x,a⟩ := prepare_at hc hd hp heq hm hr hv hu
  letI : Nonempty s := hs.to_subtype
  obtain ⟨T,ht⟩ := maximum_exists K (adjoin g fun i : s => F i)
  obtain ⟨hn,he⟩ := a.normal_eq ht
  have hu' := contact_at a hc hd hp heq ht
  refine ⟨s,hs,hcard,?_,g,a.support.mem,T,ht,hn,?_,he,hu',
    hu'.limit.lower (he.ge a.support.mem) (fun k hk => ⟨(ht k hk).1 none,le_rfl⟩)
      (Set.Subset.refl _)⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k hk => a.zeros k hk ⟨i,hi⟩⟩
  intro k hk
  obtain ⟨i,hi⟩ := (ht _ hk.1).2
  refine ⟨hk.1,?_⟩
  rw [← hi]
  cases i with
  | none => exact (a.support.mem k hk.1).2 hk.2
  | some j => exact a.zeros k hk j

end TangentChains.Length
