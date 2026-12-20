import AnalyticOverlaps.FieldRealTube

/-!
# Fixed points and injectivity from real interval assumptions
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

structure IntervalBranch (l r : ℝ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F (realInterval l r)
  maps : MapsTo F (realInterval l r) (realInterval l r)
  regular : ∀ z ∈ realInterval l r, deriv F z ≠ 0
  contracts : ∀ z ∈ realInterval l r, ‖deriv F z‖ < 1

variable {l r : ℝ} {F : ℂ → ℂ}
namespace IntervalBranch
open realInterval

lemma real_deriv (h : IntervalBranch l r F) (hlr : l < r) :
    RealOn (realInterval l r) (deriv F) := by
  obtain ⟨δ, hd, ha⟩ := analytic_tube h.analytic
  have hr := (real_tube hlr hd ha h.maps).deriv isOpen_thickening ha
  exact fun x hx => hr x (self_subset_thickening hd _ hx)

lemma real_continuous (h : IntervalBranch l r F) :
    ContinuousOn (fun x : ℝ => (F x).re) (Icc l r) := by
  intro x hx
  exact (h.analytic _ (ofReal_mem hx)).differentiableAt.hasDerivAt.real_of_complex
    |>.continuousAt.continuousWithinAt

lemma fixed (h : IntervalBranch l r F) (hlr : l < r) :
    ∃ b : ℝ, (b : ℂ) ∈ realInterval l r ∧ F b = b := by
  have hm (x : ℝ) (hx : x ∈ Icc l r) : (F x).re ∈ Icc l r := by
    obtain ⟨y, hy, he⟩ := h.maps (ofReal_mem hx)
    simpa only [← he, Complex.ofReal_re] using hy
  have hl := (hm l (left_mem_Icc.mpr hlr.le)).1
  have hr := (hm r (right_mem_Icc.mpr hlr.le)).2
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc' hlr.le
    (h.real_continuous.sub continuousOn_id)
    (show (0 : ℝ) ∈ Icc ((F r).re - r) ((F l).re - l) from
      ⟨sub_nonpos.mpr hr, sub_nonneg.mpr hl⟩)
  refine ⟨b, ofReal_mem hb, Complex.ext ?_ (real (h.maps (ofReal_mem hb)))⟩
  exact sub_eq_zero.mp he

lemma separates (h : IntervalBranch l r F) (hlr : l < r) {x y : ℝ}
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hxy : x < y) : F x ≠ F y := by
  intro he
  have hs : Icc x y ⊆ Icc l r := Icc_subset_Icc hx.1 hy.2
  have hd (t : ℝ) (ht : t ∈ Ioo x y) :
      HasDerivAt (fun u : ℝ => (F u).re) (deriv F t).re t :=
    (h.analytic _ (ofReal_mem (hs (Ioo_subset_Icc_self ht)))).differentiableAt.hasDerivAt
      |>.real_of_complex
  obtain ⟨t, ht, hv⟩ := exists_hasDerivAt_eq_zero (f' := fun u => (deriv F u).re)
    hxy (h.real_continuous.mono hs) (congrArg Complex.re he) hd
  have hm := ofReal_mem (hs (Ioo_subset_Icc_self ht))
  exact h.regular _ hm (Complex.ext hv (h.real_deriv hlr t hm))

theorem injective (h : IntervalBranch l r F) (hlr : l < r) :
    InjOn F (realInterval l r) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  rcases lt_trichotomy x y with hl | rfl | hr
  · exact (h.separates hlr hx hy hl he).elim
  · rfl
  · exact (h.separates hlr hy hx hr he.symm).elim

end IntervalBranch
end AnalyticOverlaps.Field
