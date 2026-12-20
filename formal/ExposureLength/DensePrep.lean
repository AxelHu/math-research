import ExposureLength.DenseTransfer

/-! Prepare the polar perturbation under density at a single point.
Only strict feasibility on one exposed face is needed at this step. -/

noncomputable section
namespace TangentChains.Length

open Reduction Sections Depth
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {K : Set E} {R : E → ℝ}
    {p : E} {v : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}

theorem prepare_at (hc : ConeHyp K) (hd : ExposedDenseAt K p)
    (hp : p ∈ zeros K R) (heq : DualPos (tangent K p) = DualFace K R)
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
    obtain ⟨y,hy,hy',hy0,_⟩ := transfer_at hc hd hp heq hx hh
      (one_pos.trans_eq h1.symm) hg.mem hg.zero (F := (Fin.elim0 : Fin 0 → E →ₗ[ℝ] ℝ))
      (fun _ _ i => Fin.elim0 i) (fun i => Fin.elim0 i)
    obtain ⟨i,_⟩ := hcov y ⟨hy,hy',hy0⟩
    exact ⟨i,i.property⟩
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

end TangentChains.Length
