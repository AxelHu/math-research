import ExposureLength.ExposureStep
import ExposureLength.NormalPoint

/-! Each strict exposure consumes at least one original slot.
A nontrivial radial intersection at a terminal defect is charged
to the nonempty list that is still present. -/

noncomputable section
namespace TangentChains.Length

open Reduction Sections Depth
open scoped Classical

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {p x : E} {h : E →ₗ[ℝ] ℝ}

theorem length_bound (hc : ConeHyp K) (m : ℕ) :
    ∀ (G : Set E), Stage K p x h G →
      ∀ (ι : Type u) [Fintype ι] (F : ι → E →ₗ[ℝ] ℝ),
        Fintype.card ι ≤ m → PositiveCover (K ∩ G) F h →
        (∀ i, F i p = 0) → (∀ i, F i x ≤ 0) →
        ∃ (B : Set E) (n : ℕ), Steps G B n ∧ ¬B ⊆ axis (tangent K p) ∧
          ¬B ⊆ closure (radial K p ∩ B) ∧ n + extra K p B ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G a ι _ F hcard hy hp hx
    by_cases hd : G ⊆ closure (radial K p ∩ G)
    · obtain ⟨A,hA,ha,s,hs,hcov⟩ := a.advance hc hd hy hp hx
      obtain ⟨B,n,hn,hb,hb',hm⟩ := ih s.card (hs.trans_le hcard) A ha s
        (fun i : s => F i) (by simp) hcov (fun i => hp i) (fun i => hx i)
      exact ⟨B,n+1,Steps.next hA hn,hb,hb',by omega⟩
    exact ⟨G,0,Steps.stop G,a.outside,hd,by rw [zero_add]; exact (a.afford hy).trans hcard⟩

variable {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem defect_at_normal (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ k ∈ K, 0 ≤ R k) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h)
    (hp : p ∈ zeros K R) (he : DualPos (tangent K p) = DualFace K R) :
    DefectAt K p (live K F R).card := by
  obtain ⟨v,hv,hrep⟩ := representatives K R
  have hv' := transfer_ratio hh hu hrep.controls
  obtain ⟨y,hy,h1,hf⟩ := projected_zero hc hm hv hrep hv' hr
  rw [← tangent_of_normal hc he] at hy
  have ha : Stage K p y v (tangent K p) :=
    ⟨tangent_region hc p,isClosed_closure,Set.Subset.refl _,tangent_axis hc p,
      hy,one_pos.trans_eq h1.symm,he.ge hv,axis_of_controls hc he hv hrep.controls⟩
  let s := live K F R
  have hcov : PositiveCover (K ∩ tangent K p) (fun i : s => F i) v := by
    intro k hk ht
    obtain ⟨i,hi,hi'⟩ := live_cover hc hm hr hv k ⟨hk.1,ht⟩
    exact ⟨⟨i,hi⟩,hi'⟩
  exact length_bound hc s.card _ ha s (fun i : s => F i) (by simp) hcov
    (fun i => (Finset.mem_filter.mp i.property).2 p hp) (fun i => hf i)

theorem defect_of_ratio (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ k ∈ K, 0 ≤ R k) (hh : h ∈ DualFace K R) (hu : UnboundedRatio K R h) :
    Defect K (Fintype.card ι) := by
  obtain ⟨p,hp,hne,he⟩ := normal_point hc hm hr (zero_dimension hc hm hr hu)
  obtain ⟨G,n,hs,hg,hd,hb⟩ := defect_at_normal hc hm hr hh hu hp he
  exact ⟨p,hp.1,hne,G,n,hs,hg,hd,hb.trans (Finset.card_le_univ _)⟩

end TangentChains.Length
