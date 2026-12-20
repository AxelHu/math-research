import TangentChains.ClosedContacts
import TangentChains.UnitSupport
import TangentChains.SectionFloor

/-! Domination is equivalent to a strictly positive lower bound on
each normalized section outside the corresponding contact set. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {h v : E →ₗ[ℝ] ℝ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ} {m : ℕ}

theorem transfer_ratio (hv : v ∈ DualFace K R) (hu : UnboundedRatio K R v)
    (hb : Controls K R h) : UnboundedRatio K R h := by
  intro c hc
  let A := ‖LinearMap.toContinuousLinearMap v‖
  have ha : 0 ≤ A := norm_nonneg _
  obtain ⟨x,hx,he⟩ := hu (A*c) (mul_nonneg ha hc)
  refine ⟨x,hx,?_⟩
  by_contra! hf
  have ht : v x ≤ A * h x := (le_abs_self _).trans (hb v (Submodule.subset_span hv) _ hx)
  rw [mul_assoc] at he
  exact he.not_ge (ht.trans (mul_le_mul_of_nonneg_left hf ha))

theorem unbounded_section [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (hv : v ∈ DualFace K R) (hu : UnboundedRatio K R v) :
    ∃ h ∈ DualFace K R, DualFace K h = DualFace K R ∧ UnboundedRatio K R h ∧
      ∃ a ∈ stdSimplex ℝ ι, average F a ∈ DualFace K h ∧
        (∃ p ∈ K, average F a p = 1) ∧
        ∃ s : Finset ι, s ⊆ live K F R ∧ s.card < Fintype.card ι ∧
          s.card + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
          LinearMap.toContinuousLinearMap (average F a) ∉ contacts K h (cuts F (average F a) s) ∧
          ¬LowerBound K h (cuts F (average F a) s) (average F a) := by
  obtain ⟨h,hh,hb⟩ := face_gauge K R
  have hctrl : Controls K R h := hb
  have hu' := transfer_ratio hv hu hctrl
  have he := face_of_control hh hctrl
  obtain ⟨a,ha,hg,p,hp,h1⟩ := unit_support hc hm hr hh (positive_point hu')
  obtain ⟨s,hsub,hsmall,hdim,hn,_⟩ :=
    select_section hc hm hr ha hg ⟨p,hp,zero_lt_one.trans_eq h1.symm⟩ hh hu'
  exact ⟨h,hh,he,hu',a,ha,he.ge hg,⟨p,hp,h1⟩,s,hsub,hsmall,hdim,hn,
    no_lower_of_ratio hc hm hr (fun _ hx => average_le ha hm hx) hu' s⟩

theorem domination_iff_bounded (hc : ConeHyp K) :
    DominationFor K (Fin m) ↔ BoundedSections K m := by
  refine ⟨bounded_of_domination hc,?_⟩
  intro h F R hm hr v hv
  by_contra! hu
  obtain ⟨w,hw,_,_,a,_,hg,_,s,_,hs,_,hn,hlo⟩ := unbounded_section hc hm hr hv hu
  exact hlo (h w (fun p hp => (hw p hp).1) s (by simpa using hs)
    (cuts F (average F a) s) _ hg hn)

end TangentChains.Sections
