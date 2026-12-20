import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
A calculus proof of the weighted-mean comparison in Lemma 2.
The derivatives specify the numerator and denominator densities.
Cauchy's mean value theorem replaces integration. For reweighting
we split at the point where the instantaneous slope equals the chord.
-/

noncomputable section
namespace TwoIndicators

open Set

structure Curve (q : ℝ) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  w : ℝ → ℝ
  pos : ∀ x, 0 < x → 0 < w x
  dx : ∀ x, 0 < x → HasDerivAt X (x^(q-1) * w x) x
  dy : ∀ x, 0 < x → HasDerivAt Y (w x) x

variable {q a b c d : ℝ}

namespace Curve

def chord (C : Curve q) (a b : ℝ) : ℝ :=
  (C.X b - C.X a) / (C.Y b - C.Y a)

theorem y_inc (C : Curve q) (ha : 0 < a) (hab : a < b) :
    0 < C.Y b - C.Y a := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope C.Y C.w hab
    (fun x hx => (C.dy x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => C.dy x (ha.trans hx.1))
  rw [← div_pos_iff_of_pos_right (sub_pos.mpr hab), ← h]
  exact C.pos _ (ha.trans ht.1)

theorem interior_slope (C : Curve q) (ha : 0 < a) (hab : a < b) :
    ∃ t ∈ Ioo a b, C.chord a b = t^(q-1) := by
  obtain ⟨t,ht,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope C.X
    (fun x => x^(q-1) * C.w x) hab
    (fun x hx => (C.dx x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => C.dx x (ha.trans hx.1)) C.Y C.w
    (fun x hx => (C.dy x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => C.dy x (ha.trans hx.1))
  refine ⟨t,ht,?_⟩
  rw [chord, div_eq_iff (C.y_inc ha hab).ne']
  apply mul_right_cancel₀ (C.pos t (ha.trans ht.1)).ne'
  exact h.symm.trans (by ring)

theorem adjacent (C : Curve q) (hq : 1 < q) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    C.chord a b < C.chord a c ∧ C.chord a c < C.chord b c := by
  have hb := ha.trans hab
  have h : C.chord a b < C.chord b c := by
    obtain ⟨s,hs,he⟩ := C.interior_slope ha hab
    obtain ⟨t,ht,hf⟩ := C.interior_slope hb hbc
    rw [he,hf]
    exact Real.rpow_lt_rpow (ha.trans hs.1).le (hs.2.trans ht.1) (sub_pos.mpr hq)
  rw [chord, chord, div_lt_div_iff₀ (C.y_inc ha hab) (C.y_inc hb hbc)] at h
  have hac := hab.trans hbc
  constructor
  · rw [chord, chord, div_lt_div_iff₀ (C.y_inc ha hab) (C.y_inc ha hac)]
    linarith only [h]
  · rw [chord, chord, div_lt_div_iff₀ (C.y_inc ha hac) (C.y_inc hb hbc)]
    linarith only [h]

theorem shift (C : Curve q) (hq : 1 < q) (ha : 0 < a)
    (hab : a < b) (hcd : c < d) (hac : a < c) (hbd : b < d) :
    C.chord a b < C.chord c d :=
  (C.adjacent hq ha hab hbd).1.trans (C.adjacent hq ha hac hcd).2

private theorem decrease {f g : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Ioo a b, g x < 0) :
    f b < f a := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x ⟨hx.1.le,hx.2.le⟩)
  have h := hg t ht
  rw [he, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at h
  exact sub_neg.mp h

theorem reweight (C D : Curve q) (hq : 1 < q) (ha : 0 < a) (hab : a < b)
    (hratio : StrictAntiOn (fun x => D.w x / C.w x) (Ioi 0)) :
    D.chord a b < C.chord a b := by
  obtain ⟨t,ht,he⟩ := C.interior_slope ha hab
  have ht₀ := ha.trans ht.1
  let m := C.chord a b
  let r := D.w t / C.w t
  let f := fun x => (D.X x - m * D.Y x) - r * (C.X x - m * C.Y x)
  let g := fun x => (x^(q-1)-m) * (D.w x - r*C.w x)
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have hD := (D.dx x hx).sub ((D.dy x hx).const_mul m)
    have hC := (C.dx x hx).sub ((C.dy x hx).const_mul m)
    convert hD.sub (hC.const_mul r) using 1
    dsimp [g]
    ring
  have h₁ : f t < f a := by
    refine decrease (g := g) ht.1 (fun x hx => hf x (ha.trans_le hx.1)) ?_
    intro x hx
    have hx₀ := ha.trans hx.1
    have hr : r < D.w x / C.w x := hratio hx₀ ht₀ hx.2
    refine mul_neg_of_neg_of_pos (sub_neg.mpr ?_) (sub_pos.mpr ?_)
    · exact (Real.rpow_lt_rpow hx₀.le hx.2 (sub_pos.mpr hq)).trans_eq he.symm
    · exact (lt_div_iff₀ (C.pos x hx₀)).mp hr
  have h₂ : f b < f t := by
    refine decrease (g := g) ht.2 (fun x hx => hf x (ht₀.trans_le hx.1)) ?_
    intro x hx
    have hx₀ := ht₀.trans hx.1
    have hr : D.w x / C.w x < r := hratio ht₀ hx₀ hx.1
    refine mul_neg_of_pos_of_neg (sub_pos.mpr ?_) (sub_neg.mpr ?_)
    · exact he.trans_lt (Real.rpow_lt_rpow ht₀.le hx.1 (sub_pos.mpr hq))
    · exact (div_lt_iff₀ (C.pos x hx₀)).mp hr
  have hC : C.X b-C.X a = m * (C.Y b-C.Y a) :=
    (div_eq_iff (C.y_inc ha hab).ne').mp rfl
  change (D.X b-D.X a) / (D.Y b-D.Y a) < m
  rw [div_lt_iff₀ (D.y_inc ha hab)]
  have h := h₂.trans h₁
  dsimp [f] at h
  linarith only [h, congrArg (r * ·) hC]

end Curve
end TwoIndicators
