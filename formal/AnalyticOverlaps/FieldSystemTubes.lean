import AnalyticOverlaps.FieldCompactTube

/-!
# Common nested invariant tubes from the interval assumptions
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

structure TubeBranch (Ω : Set ℂ) (F : ℂ → ℂ) : Prop extends Branch Ω F where
  injective : InjOn F Ω
  upper : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ x ∈ Ω, ∀ y ∈ Ω, ‖F x - F y‖ ≤ ρ * ‖x - y‖

variable {ι : Type*} {l r s : ℝ} {F : ℂ → ℂ} {φ : ι → ℂ → ℂ}
open realInterval

theorem IntervalBranch.tubes (h : IntervalBranch l r F) (hlr : l < r) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s ≤ δ → TubeBranch (thickening s (realInterval l r)) F := by
  have hc := compact l r
  obtain ⟨a, ha, hi⟩ := compact_injective_tube hc h.analytic (h.injective hlr) h.regular
  obtain ⟨b, hb, ρ, hρ, hρ', hu, hd⟩ := compact_upper_tube hc
    ⟨l, ofReal_mem (left_mem_Icc.mpr hlr.le)⟩ h.analytic h.contracts
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro t ht ht'
  obtain ⟨hj, hj'⟩ := hi t (ht'.trans (min_le_left _ _))
  let Ω := thickening t (realInterval l r)
  have hsub : Ω ⊆ thickening b (realInterval l r) :=
    thickening_mono (ht'.trans (min_le_right _ _)) _
  have hf := hu.mono hsub
  have hbound (x : ℂ) (hx : x ∈ Ω) (y : ℂ) (hy : y ∈ Ω) :
      ‖F x - F y‖ ≤ ρ * ‖x - y‖ :=
    ((convex l r).thickening t).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hf _ hz).differentiableAt) (fun z hz => hd z (hsub hz)) hy hx
  have hm : MapsTo F Ω Ω := by
    intro x hx
    obtain ⟨y, hy, hdxy⟩ := mem_thickening_iff.mp hx
    refine mem_thickening_iff.mpr ⟨F y, h.maps hy, ?_⟩
    rw [dist_eq_norm] at hdxy ⊢
    exact (hbound x hx y (self_subset_thickening ht _ hy)).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hρ'.le).trans_lt hdxy)
  exact ⟨⟨hf, hm, hj', real_tube hlr ht hf h.maps⟩, hj, ρ, hρ, hρ', hbound⟩

lemma common_tubes [Finite ι] (i : ι) (h : ∀ j, IntervalBranch l r (φ j)) (hlr : l < r) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s ≤ δ →
      ∀ j, TubeBranch (thickening s (realInterval l r)) (φ j) := by
  classical
  letI := Fintype.ofFinite ι
  choose d hd hh using fun j => (h j).tubes hlr
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ d ⟨i, Finset.mem_univ _⟩
  exact ⟨d j, hd j, fun t ht ht' k => hh k t ht (ht'.trans (hmin k (Finset.mem_univ _)))⟩

lemma IntervalBranch.attractor (h : IntervalBranch l r F) (hlr : l < r) (hs : 0 < s)
    (ht : TubeBranch (thickening s (realInterval l r)) F) :
    ∃ b a ρ : ℝ, (b : ℂ) ∈ realInterval l r ∧ 0 < |a| ∧ |a| < 1 ∧
      Attractor (thickening s (realInterval l r)) F b a ρ := by
  obtain ⟨b, hb, hfix⟩ := h.fixed hlr
  obtain ⟨ρ, hρ, hρ', hu⟩ := ht.upper
  let a := (deriv F b).re
  have ha : deriv F b = (a : ℂ) := Complex.ext rfl (h.real_deriv hlr b hb)
  have hv : ‖deriv F b‖ = |a| := by rw [ha, Complex.norm_real, Real.norm_eq_abs]
  have hb' := self_subset_thickening hs _ hb
  refine ⟨b, a, ρ, hb, hv ▸ norm_pos_iff.mpr (h.regular _ hb), hv ▸ h.contracts _ hb,
    isOpen_thickening, (compact l r).isBounded.thickening, ht.analytic, ht.maps, hb',
    hfix, ha, ?_, hρ.le, hρ', ?_⟩
  · rw [← ha]
    exact h.regular _ hb
  · intro z hz
    simpa only [hfix] using hu z hz _ hb'

end AnalyticOverlaps.Field
