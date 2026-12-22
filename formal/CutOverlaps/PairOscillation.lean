import CutOverlaps.PairRadial

/-! The logarithmic derivative of a conjugated letter is constant
only when that letter becomes affine. -/

noncomputable section
open Set
namespace CutOverlaps.Line.Swap
open Angles

variable {A : Type*} {f : A → ℝ → ℝ} {g h u : ℝ → ℝ} {c : ℝ}

def twist (h u : ℝ → ℝ) (x : ℝ) := reading (h ∘ u) x - reading h x

theorem twist_analytic (hh : Regular h) (hu : Regular u) (inv : MapsTo u segment segment) :
    AnalyticOnNhd ℝ (twist h u) segment :=
  (hh.compose hu inv).analytic.sub hh.analytic

theorem constant_abs {r : ℝ → ℝ} (cont : ContinuousOn r segment)
    (nz : ∀ x ∈ segment, r x ≠ 0) (hc : c ∈ segment)
    (eq : ∀ x ∈ segment, |r x| = |r c|) :
    ∀ x ∈ segment, r x = r c := by
  intro x hx
  rcases abs_eq_abs.mp (eq x hx) with h|h
  · exact h
  have miss : (0:ℝ) ∉ r '' segment := by
    rintro ⟨z,hz,e⟩
    exact nz z hz e
  exfalso
  have conn : IsPreconnected segment := (convex_Icc _ _).isPreconnected
  rcases le_total (r c) 0 with neg|pos
  · exact miss (conn.intermediate_value hc hx cont ⟨neg,by linarith only [h,neg]⟩)
  exact miss (conn.intermediate_value hx hc cont ⟨by linarith only [h,pos],pos⟩)

theorem uniform_slope (hh : Regular h) (hu : Regular u)
    (inv : MapsTo u segment segment) (hc : c ∈ segment)
    (flat : ∀ x ∈ segment, twist h u x = twist h u c) :
    ∃ m : ℝ, ∀ x ∈ segment, deriv h (u x) * deriv u x = m * deriv h x := by
  let r (x : ℝ) := deriv (h ∘ u) x / deriv h x
  have lhs := hh.compose hu inv
  have nz (x) (hx : x ∈ segment) : r x ≠ 0 := div_ne_zero (lhs.nz _ hx) (hh.nz _ hx)
  have cont : ContinuousOn r segment := lhs.smooth.deriv.continuousOn.div
    hh.smooth.deriv.continuousOn hh.nz
  have eq (x) (hx : x ∈ segment) : Real.log |r x| / Real.log 2 = twist h u x := by
    unfold r twist reading radial
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,
      Real.log_div (abs_ne_zero.mpr (lhs.nz _ hx)) (abs_ne_zero.mpr (hh.nz _ hx)),sub_div]
  have absolute (x) (hx : x ∈ segment) : |r x| = |r c| := by
    apply Real.log_injOn_pos (abs_pos.mpr (nz _ hx)) (abs_pos.mpr (nz _ hc))
    apply (div_left_inj' (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne').mp
    rw [eq _ hx,eq _ hc,flat _ hx]
  refine ⟨r c,fun x hx => ?_⟩
  have value := (div_eq_iff (hh.nz _ hx)).mp (constant_abs cont nz hc absolute x hx)
  rwa [deriv_comp x (hh.diff (inv hx)) (hu.diff hx)] at value

theorem nonconstant (s : Interval f) (q : Linearizer g c) (hc : c ∈ segment)
    (nc : ¬ Nonempty (Chart f)) :
    ∃ j : A, ¬ ∀ x ∈ segment, twist q.h (f j) x = twist q.h (f j) c := by
  by_contra! flat
  have affine := fun j => uniform_slope (coordinate q) (letter s j) (s.forward j) hc (flat j)
  choose m hm using affine
  have size (j : A) : 0 < |m j| ∧ |m j| < 1 := by
    obtain ⟨x,hx,fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      (s.analytic j).continuousOn zero_le_one (s.forward j)
    have h := hm j x hx
    rw [fix.eq,mul_comm (m j)] at h
    rw [← mul_left_cancel₀ (q.regular x hx) h]
    exact s.slope j x hx
  exact nc ⟨⟨q.h,m,size,q.C,q.pos,q.upper,q.lower,
    fun j => q.differences (s.forward j) (s.analytic j) (hm j)⟩⟩

end CutOverlaps.Line.Swap
