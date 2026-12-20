import ProjectiveMultipliers.FivePowers
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-! Four commutators suffice. Pairing a geometric sequence and its
inverse turns nine consecutive samples into five polynomial moments.
The sample at zero is automatic for a determinant-one matrix. -/

noncomputable section

namespace ProjectiveMultipliers

open scoped ComplexConjugate

private def symPoly (j : ℕ) (x : ℂ) : ℂ :=
  match j with
  | 0 => 2
  | 1 => x
  | 2 => x^2 - 2
  | 3 => x^3 - 3*x
  | _ => x^4 - 4*x^2 + 2

private theorem poly_eval {z : ℂ} (hz : z ≠ 0) {j : ℕ} (hj : j < 5) :
    symPoly j (z+z⁻¹) = z^j + z⁻¹^j := by
  interval_cases j <;> simp only [symPoly] <;> field_simp <;> ring

private theorem poly_conj {j : ℕ} (hj : j < 5) (x : ℂ) :
    symPoly j (conj x) = conj (symPoly j x) := by
  interval_cases j <;> simp only [symPoly, map_sub, map_mul, map_pow, map_ofNat, map_add]

private theorem poly_two {j : ℕ} (hj : j < 5) : symPoly j 2 = 2 := by
  interval_cases j <;> simp only [symPoly] <;> ring

private theorem poly_samples {a b c d e x y z u v : ℂ}
    (ha : a ≠ 0) (hy : x ≠ y) (hz : x ≠ z) (hu : x ≠ u) (hv : x ≠ v) :
    ∃ j < 5, a*symPoly j x + b*symPoly j y + c*symPoly j z +
      d*symPoly j u + e*symPoly j v ≠ 0 := by
  by_contra! h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  simp only [symPoly] at h₀ h₁ h₂ h₃ h₄
  obtain ⟨j,hj,hj'⟩ := five_samples (b := b) (c := c) (d := d) (e := e) ha hy hz hu hv
  apply hj'
  interval_cases j
  · linear_combination h₀ / 2
  · linear_combination h₁
  · linear_combination h₂ + h₀
  · linear_combination h₃ + 3*h₁
  · linear_combination h₄ + 4*h₂ + 3*h₀

private theorem outside_nonzero {x : ℂ} (hx : 1 ≤ ‖x‖) : x ≠ 0 := by
  intro h
  rw [h, norm_zero] at hx
  exact (not_lt_of_ge hx) zero_lt_one

private theorem outside_inj {x y : ℂ} (hx : 1 < ‖x‖) (hy : 1 ≤ ‖y‖)
    (hne : x ≠ y) : x+x⁻¹ ≠ y+y⁻¹ := by
  have h₀ := outside_nonzero hx.le
  have h₁ := outside_nonzero hy
  have hxy : x*y ≠ 1 := by
    intro h
    have ht : 1 < ‖x*y‖ := by rw [norm_mul]; exact one_lt_mul_of_lt_of_le hx hy
    rw [h, norm_one] at ht
    exact lt_irrefl _ ht
  intro h
  apply mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hxy)
  field_simp at h
  linear_combination h

private theorem square_expansion (p q : ℂ) {u : ℂ} (hu : u ≠ 0) {j : ℕ} (hj : j < 5) :
    (p-q*(u^j+u⁻¹^j))^2 = (-2*p*q)*symPoly j (u+u⁻¹) +
      q^2*symPoly j (u^2+(u^2)⁻¹) + (p^2+2*q^2) := by
  rw [poly_eval hu hj, poly_eval (pow_ne_zero 2 hu) hj,
    ← inv_pow, pow_right_comm u 2 j, pow_right_comm u⁻¹ 2 j]
  have he : u^j*u⁻¹^j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  linear_combination 2*q^2*he

/-- For p=2ad and q=bc the last hypothesis is det W=1. -/
theorem four_traces {p q u : ℂ} (hu : 1 < ‖u‖) (hrot : u ≠ conj u)
    (hp : p ≠ 0) (hq : q ≠ 0) (hd : p - 2*q = 2) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧
      (p-q*(u^j+u⁻¹^j))^2 ≠ conj ((p-q*(u^j+u⁻¹^j))^2) := by
  let x := u+u⁻¹
  let y := u^2+(u^2)⁻¹
  have hu₂ : ‖u‖ < ‖u^2‖ := by
    rw [norm_pow]
    simpa only [pow_one] using (pow_right_strictMono₀ hu (show 1 < 2 by decide))
  have huy := (hu.trans hu₂).le
  have hxy : x ≠ y := outside_inj hu huy (ne_of_apply_ne (fun z => ‖z‖) hu₂.ne)
  have hxx : x ≠ conj x := by
    simp only [x, map_add, map_inv₀]
    exact outside_inj hu (by simpa only [Complex.norm_conj] using hu.le) hrot
  have hxy' : x ≠ conj y := by
    simp only [x, y, map_add, map_inv₀]
    apply outside_inj hu (by simpa only [Complex.norm_conj] using huy)
    exact ne_of_apply_ne (fun z => ‖z‖) (by simpa only [Complex.norm_conj] using hu₂.ne)
  have hx₂ : x ≠ 2 := by
    have hne : u ≠ 1 := by
      intro h
      rw [h, norm_one] at hu
      exact lt_irrefl _ hu
    simpa only [inv_one, one_add_one_eq_two] using
      outside_inj hu (by rw [norm_one]) hne
  let a := -2*p*q
  let b := q^2
  let c := p^2+2*q^2
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hp) hq
  obtain ⟨j,hj,hj'⟩ := poly_samples (b := b) (c := -conj a) (d := -conj b)
    (e := (c-conj c)/2) ha hxy hxx hxy' hx₂
  have hn : (p-q*(u^j+u⁻¹^j))^2 ≠ conj ((p-q*(u^j+u⁻¹^j))^2) := by
    have he : (p-q*(u^j+u⁻¹^j))^2 = a*symPoly j x + b*symPoly j y + c :=
      square_expansion p q (outside_nonzero hu.le) hj
    rw [he]
    simp only [map_add, map_mul]
    intro h
    apply hj'
    rw [poly_conj hj, poly_conj hj, poly_two hj]
    linear_combination h
  have hj₀ : j ≠ 0 := by
    intro h
    apply hn
    rw [h, pow_zero, pow_zero, one_add_one_eq_two, mul_comm q, hd, map_pow, map_ofNat]
  exact ⟨j,by omega,by omega,hn⟩

end ProjectiveMultipliers
