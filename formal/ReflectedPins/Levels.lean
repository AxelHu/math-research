import ReflectedPins.Local

/-! Summing the one-step union bounds, with the integral rank threshold separated from the real rate q. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j k a b l L r : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

namespace Local

variable {D} (T : D.Local a L δ)
include T

theorem angles : q-3*δ ≤ ∑ i ∈ range p, D.angle δ L i := by
  apply le_of_mul_le_mul_right _ T.wide.length
  rw [sum_mul]
  simp only [D.angle_scale δ (Nat.cast_pos.mp T.wide.length)]
  have he := D.Q_total T.wide.pos (show L ≤ n by have := T.fit;omega)
  linarith only [T.wide.pay,he]

theorem many (hr : (r:ℝ)-1+(p+3)*δ < q) :
    (r:ℝ) ≤ ∑ i ∈ range p, D.strong δ L i := by
  have hh : (∑ i ∈ range p, D.angle δ L i) ≤
      (∑ i ∈ range p, (D.strong δ L i+δ)) := by
    apply sum_le_sum
    intro i _
    unfold strong
    split
    · have he : D.angle δ L i ≤ 1 := (mean_unit (D.Q_unit δ i) _ _).2
      linarith only [he,T.wide.pos]
    · rename_i he
      exact (lt_of_not_ge he).le.trans (le_add_of_nonneg_left le_rfl)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  have hs : (r:ℝ)-1 < ∑ i ∈ range p, D.strong δ L i := by
    linarith only [T.angles,hh,hr]
  unfold strong at hs ⊢
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs ⊢
  let k := ((range p).filter fun i => δ ≤ D.angle δ L i).card
  have hw : (r:ℝ) < (k:ℝ)+1 := by
    change (r:ℝ)-1 < (k:ℝ) at hs
    linarith only [hs]
  have hk : r < k+1 := by exact_mod_cast hw
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ hk)

theorem combined (hr : (r:ℝ)-1+(p+3)*δ < q) (hρ : ρ ≤ r-q) :
    q+ρ*D.density a L ≤ (∑ i ∈ range p, D.level a L i)+(3+8*p)*δ := by
  have hh := sum_le_sum (s:=range p) fun i hi => T.level_lower (mem_range.mp hi)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,
    card_range,nsmul_eq_mul] at hh
  obtain ⟨h₀,h₁⟩ := D.density_unit a L
  have hs := mul_le_mul_of_nonneg_left (T.many hr) h₀
  have hw := mul_le_mul_of_nonneg_left T.angles (sub_nonneg.mpr h₁)
  have hq := mul_le_mul_of_nonneg_right hρ h₀
  linarith only [hh,hs,hw,hq,mul_nonneg h₀ T.wide.pos.le]

theorem capacity (hr : (r:ℝ)-1+(p+3)*δ < q) (hρ : ρ ≤ r-q) :
    (q+ρ*D.density a L)*(3*L:ℕ) ≤ seg D.c a (3*L)+(3+8*p)*δ*(3*L:ℕ) := by
  have hw := mul_le_mul_of_nonneg_right (T.combined hr hρ)
    (Nat.cast_nonneg (α:=ℝ) (3*L))
  rw [add_mul (∑ i ∈ range p, D.level a L i),sum_mul] at hw
  have he : 0 < 3*L := Nat.mul_pos (by decide) (Nat.cast_pos.mp T.wide.length)
  unfold level at hw
  simp only [mean_scale _ _ he,D.layers] at hw
  exact hw

end Local
end Band

end Shear

end ReflectedPins
