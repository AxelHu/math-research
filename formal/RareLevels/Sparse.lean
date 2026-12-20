import RareLevels.Powers

/-! The subterminal construction. Shifts separate all incidences of
each rare column, and every resulting pair has zero leading cost and
contributes the full binary coefficient. -/

noncomputable section
namespace RareLevels
open Finset

variable {p q : ℝ}

theorem shifted_slot {ξ ζ : ℝ} (hpq : p.HolderConjugate q)
    (hζ : 0 ≤ ζ) (h : ζ < ξ) (hξ : ξ < 1) :
    let t := ξ-ζ
    let x := t-ξ/p
    0 < t ∧ t < 1 ∧ x+ξ/p = t ∧ x+ζ/p = t/q := by
  dsimp
  refine ⟨sub_pos.mpr h,by linarith only [hζ,hξ],by ring,?_⟩
  simp only [div_eq_mul_inv]
  linarith only [congrArg (fun u : ℝ => (ξ-ζ)*u) hpq.inv_add_inv_eq_one]

theorem shift_injective {I S : Type*} {ξ : I → ℝ} {ζ : S → ℝ}
    (hζ : Function.Injective ζ)
    (hsep : ∀ i j, i ≠ j → ∀ s t, |ζ s-ζ t| < |ξ i-ξ j|) :
    Function.Injective (fun a : I × S => ξ a.1 - ζ a.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  change ξ i-ζ s = ξ j-ζ t at h
  have he : ξ i-ξ j = ζ s-ζ t := by linarith only [h]
  have hij : i = j := by
    by_contra hn
    have hv := hsep i j hn s t
    rw [he] at hv
    exact lt_irrefl _ hv
  subst j
  have hst := hζ (show ζ s = ζ t by linarith only [he])
  rw [hst]

def spike (p q z : ℝ) := (q*z)^(p-1)

theorem spike_value (hpq : p.HolderConjugate q) {z : ℝ} (hz : 0 < z) :
    let v := spike p q z
    let d := z*v
    0 < d ∧ 0 < v ∧ v^q = q*d ∧ d^(1-p)*v^p = q^(p-1) := by
  let v := spike p q z
  have hq := hpq.symm.pos
  have hv : 0 < v := Real.rpow_pos_of_pos (mul_pos hq hz) _
  have h₀ : v^(q-1) = q*z := by
    simpa only [cap,one_mul,Real.one_rpow,mul_one] using
      cap_power hpq (show (0:ℝ) ≤ 1 by norm_num) hz.le
  refine ⟨mul_pos hz hv,hv,?_,?_⟩
  · change v^q = q*(z*v)
    rw [split_power hv.le hq,h₀]
    ring
  · change (z*v)^(1-p)*v^p = q^(p-1)
    rw [Real.mul_rpow hz.le hv.le,mul_assoc,← Real.rpow_add hv,sub_add_cancel,Real.rpow_one]
    unfold v spike
    rw [Real.mul_rpow hq.le hz.le,show 1-p = -(p-1) by ring,Real.rpow_neg hz.le]
    have hu := Real.rpow_pos_of_pos hz (p-1)
    field_simp

theorem disjoint_spikes {J : Type*}
    (hpq : p.HolderConjugate q) {z : J → ℝ} (hz : ∀ j, 0 < z j)
    (S : Finset J) :
    (1/q) * (∑ j ∈ S, (spike p q (z j))^q) -
      ∑ j ∈ S, z j * spike p q (z j) = 0 := by
  rw [Finset.mul_sum,← sum_sub_distrib]
  refine sum_eq_zero fun j _ => ?_
  rw [(spike_value hpq (hz j)).2.2.1,← mul_assoc,one_div,inv_mul_cancel₀ hpq.symm.pos.ne',
    one_mul,sub_self]

end RareLevels
