import ReflectedPins.Descent

/-! From equal child blocks to every translated third of the regular interval. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

variable {p k H a b l i : ℕ} {f : ℕ → ℕ → ℝ} {ζ : ℝ}

theorem flat.single (h : flat p f ζ a k l) (hl : 0 < l) (hi : i < p)
    {j : ℕ} (hj : j < k) :
    |seg (f i) (a+j*l) l - mean (f i) a (k*l)*l| ≤ ζ*l := by
  have hh := mul_le_mul_of_nonneg_right (h i hi j hj) (Nat.cast_nonneg (α:=ℝ) l)
  rw [←mean_scale _ _ hl,←sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
  exact hh

theorem flat.aligned (h : flat p f ζ a k l) (hl : 0 < l) (hi : i < p)
    {j : ℕ} (hj : j+H ≤ k) :
    |seg (f i) (a+j*l) (H*l) - mean (f i) a (k*l)*(H*l:ℕ)| ≤ ζ*(H*l:ℕ) := by
  let m := mean (f i) a (k*l)
  have he : (∑ e ∈ range H, |seg (f i) (a+j*l+e*l) l-m*l|) ≤
      ∑ _ ∈ range H, ζ*(l:ℝ) := by
    apply sum_le_sum
    intro e hh
    rw [show a+j*l+e*l = a+(j+e)*l by ring]
    exact h.single hl hi (by have := mem_range.mp hh;omega)
  have hw := (abs_sum_le_sum_abs _ _).trans he
  rw [sum_sub_distrib,seg_split,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hw
  rw [Nat.cast_mul]
  convert hw using 1
  · unfold m
    congr 2
    ring
  · ring

theorem flat.moving (h : flat p f ζ a k l) (hl : 0 < l) (hi : i < p)
    (hf : UnitData (f i)) (hH : 1 ≤ ζ*H) (hb : a ≤ b) (he : b+H*l ≤ a+k*l) :
    |seg (f i) b (H*l) - mean (f i) a (k*l)*(H*l:ℕ)| ≤ 2*ζ*(H*l:ℕ) := by
  let j := (b-a)/l
  let w := (b-a)%l
  have hw : w < l := Nat.mod_lt _ hl
  have heq : b = a+j*l+w := by
    have hh : w+l*j = b-a := Nat.mod_add_div _ _
    rw [mul_comm l j] at hh
    omega
  have hj : j+H ≤ k := by
    apply le_of_mul_le_mul_right _ hl
    rw [add_mul]
    omega
  have ha := h.aligned hl hi hj
  have hs := seg_shift hf (a+j*l) (H*l) w
  rw [←heq] at hs
  have hh : (w:ℝ) ≤ ζ*(H*l:ℕ) := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α:=ℝ) l),
      (Nat.cast_lt.mpr hw : (w:ℝ) < l)]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,(abs_le.mp hs).1,hh],
    by linarith only [(abs_le.mp ha).2,(abs_le.mp hs).2,hh]⟩

end Shear

end ReflectedPins
