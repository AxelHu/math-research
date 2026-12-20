import FiniteHeightDeficit.Regular

/-!
Integrate a lower bound at two opposite off-diagonal corners over
one quarter of the cell. The two shifted quarters are disjoint.
-/

noncomputable section
namespace FiniteHeightDeficit
open MeasureTheory Set intervalIntegral

variable {a b h C : ℝ} {f g : ℝ → ℝ} {G : ℝ → ℝ → ℝ}

def area (G : ℝ → ℝ → ℝ) (a b c d : ℝ) :=
  ∫ x in a..b, ∫ y in c..d, G x y

theorem paired_integral (hh : 0 < h) (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ x ∈ Icc a (a+h), C ≤ f x + g (x+h)) :
    h*C ≤ (∫ x in a..a+h, f x) + ∫ x in a+h..a+2*h, g x := by
  have hi : Continuous (fun x => g (x+h)) := hg.comp (continuous_id.add continuous_const)
  have hj := hf.intervalIntegrable (μ := volume) a (a+h)
  have hk := hi.intervalIntegrable (μ := volume) a (a+h)
  calc
    _ = ∫ _ in a..a+h, C := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
    _ ≤ ∫ x in a..a+h, (f x + g (x+h)) :=
      integral_mono_on (by linarith) intervalIntegrable_const (hj.add hk) hs
    _ = _ := by
      rw [intervalIntegral.integral_add hj hk,integral_comp_add_right g h,
        show a+h+h = a+2*h by ring]

theorem cell_area (hh : 0 < h) (hG : Continuous (Function.uncurry G))
    (h0 : ∀ x ∈ Icc a (a+2*h), ∀ y ∈ Icc b (b+2*h), 0 ≤ G x y)
    (hpair : ∀ x ∈ Icc a (a+h), ∀ y ∈ Icc b (b+h),
      C*h^2 ≤ G x (y+h) + G (x+h) y) :
    C*h^4 ≤ area G a (a+2*h) b (b+2*h) := by
  let H := fun x => ∫ y in b..b+2*h, G x y
  have hc : Continuous H := partial_continuous hG (by linarith)
  have h₁ : b ≤ b+h := by linarith
  have h₂ : b+h ≤ b+2*h := by linarith
  have hsplit (x : ℝ) :
      (∫ y in b..b+h, G x y) + (∫ y in b+h..b+2*h, G x y) = H x :=
    integral_add_adjacent_intervals ((section_continuous hG x).intervalIntegrable _ _)
      ((section_continuous hG x).intervalIntegrable _ _)
  have ps (x : ℝ) (hx : x ∈ Icc a (a+h)) :
      h * (C*h^2) ≤ H x + H (x+h) := by
    have hi : x+h ∈ Icc a (a+2*h) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hj : x ∈ Icc a (a+2*h) := ⟨hx.1,by linarith [hx.2]⟩
    have hbase := paired_integral (C := C*h^2) (a := b) hh
      (section_continuous hG (x+h)) (section_continuous hG x)
      (fun y hy => by simpa only [add_comm] using hpair x hx y hy)
    have hleft : 0 ≤ ∫ y in b..b+h, G x y :=
      intervalIntegral.integral_nonneg h₁ (fun y hy => h0 x hj y ⟨hy.1,hy.2.trans h₂⟩)
    have hright : 0 ≤ ∫ y in b+h..b+2*h, G (x+h) y :=
      intervalIntegral.integral_nonneg h₂ (fun y hy =>
        h0 (x+h) hi y ⟨h₁.trans hy.1,hy.2⟩)
    linarith only [hbase,hleft,hright,hsplit x,hsplit (x+h)]
  have ht := paired_integral hh hc hc ps
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)] at ht
  rw [show h*(h*(C*h^2)) = C*h^4 by ring] at ht
  exact ht

end FiniteHeightDeficit
