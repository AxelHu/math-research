import ExposureLength.PolarProjection
import ExposureLength.ExposedTransfer
import ExposureLength.StrictDescent

/-! The reduction needed for the two-form theorem. The retained
sublist is nonempty, and adjoining a new supporting form does
not increase its original length. -/

noncomputable section
namespace TangentChains.Depth

open Reduction Sections
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {x : E} {g h v : E →ₗ[ℝ] ℝ}

structure TiltData [FiniteDimensional ℝ E] (K : Set E) (R : E → ℝ) (h g : E →ₗ[ℝ] ℝ)
    (x : E) (F : ι → E →ₗ[ℝ] ℝ) : Prop where
  normal : h ∈ DualFace K R
  controls : Controls K R h
  unit : h x = 1
  mem : x ∈ polar K R
  support : MinimalSupport K R x g
  zeros : ∀ p ∈ Reduction.zeros K R, ∀ i, F i p = 0
  nonpos : ∀ i, F i x ≤ 0
  cover : ∀ p ∈ sectionPos K g h, ∃ i, 0 < F i p
  descend : ∀ t : ℝ, 0 < t → ∃ y ∈ K, ∀ i, tilt g t F i y < 0

variable [FiniteDimensional ℝ E] [Fintype ι]

theorem prepare (hc : ConeHyp K) (hd : DominationFor K (Fin 2))
    (hm : MaximumOn K F R) (hr : ∀ p ∈ K, 0 ≤ R p)
    (hv : v ∈ DualFace K R) (hu : UnboundedRatio K R v) :
    ∃ s : Finset ι, s.Nonempty ∧ s.card < Fintype.card ι ∧
      ∃ h g x, TiltData K R h g x (fun i : s => F i) := by
  obtain ⟨h,hh,he⟩ := representatives K R
  have hratio := transfer_ratio hv hu he.controls
  obtain ⟨x,hx,h1,hf⟩ := projected_zero hc hm hh he hratio hr
  obtain ⟨g,hg⟩ := minimal_support K R x
  have hy (p) (hp : p ∈ sectionPos K g h) : ∃ i ∈ live K F R, 0 < F i p :=
    live_cover hc hm hr hh p ⟨hp.1,hp.2.1⟩
  obtain ⟨s,hs,hcov,hw⟩ := minimal_cover _ _ _ hy
  let G (i : s) := F i
  obtain ⟨z,hz,he'⟩ := positive_pivots (F := G) (section_operations hc g h) hcov hw
  have hzero (p) (hp : p ∈ zeros K R) (i : s) : G i p = 0 :=
    (Finset.mem_filter.mp (hs i.property)).2 p hp
  have hneg (i : s) : G i x ≤ 0 := hf i
  have hdes (t : ℝ) (ht : 0 < t) := strict_descent hc hx hg hzero hneg hz he' ht
  have hne : s.Nonempty := by
    by_contra hs'
    have hl (p : E) (hp : p ∈ K) (heq : g p = 0) : 0 ≤ (-h) p := by
      change 0 ≤ -h p
      rw [neg_nonneg]
      by_contra! hp'
      obtain ⟨i,_⟩ := hcov p ⟨hp,hp',heq⟩
      exact hs' ⟨i,i.property⟩
    have hn := sign_on_face hc hd hx hh (one_pos.trans_eq h1.symm) hg.mem hg.zero
      (L := -h) (fun _ hp => neg_eq_zero.mpr ((hh _ hp.1).2 hp.2)) hl
    rw [LinearMap.neg_apply,h1,neg_nonneg] at hn
    exact one_pos.not_ge hn
  have hs' : s ≠ Finset.univ := by
    intro hall
    obtain ⟨y,hyk,hd'⟩ := hdes 1 one_pos
    obtain ⟨j,hj⟩ := (hm y hyk).2
    let i : s := ⟨j,hall.symm ▸ Finset.mem_univ j⟩
    have ht : g y + 1 * F j y < 0 := hd' i
    rw [one_mul,hj] at ht
    exact ht.not_ge (add_nonneg (hg.mem y hyk).1 (hr _ hyk))
  exact ⟨s,hne,Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hs'),
    h,g,x,⟨hh,he.controls,h1,hx,hg,hzero,hneg,hcov,hdes⟩⟩

end TangentChains.Depth
