import DependentOverlaps.Reveal.Mass

/-!
A finite logarithmic comparison and the bounds for conditional entropy.
The comparison law need only be absolutely continuous with respect to the
ambient law. The two supports may have different cardinalities.
-/

noncomputable section
namespace DependentOverlaps.Reveal
open Finset

theorem log_bound {ω : Type*} {e : Finset ω} {q : ω → ℝ}
    (hq : ∀ x ∈ e, 0 < q x) (h1 : ∑ x ∈ e, q x = 1) {b : ℝ} (hb : 0 < b)
    (v : ω → ℝ) (hv : ∀ x ∈ e, 0 < v x) (hs : (∑ x ∈ e, q x * v x) ≤ b) :
    (∑ x ∈ e, q x * Real.log (v x)) ≤ Real.log b := by
  have h :
      (∑ x ∈ e, (q x * Real.log (v x) - q x * Real.log b)) ≤
      ∑ x ∈ e, ((q x * v x) * b⁻¹ - q x) := by
    refine sum_le_sum fun x hx => ?_
    have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hv x hx) hb)) (hq x hx).le
    rw [Real.log_div (hv x hx).ne' hb.ne', div_eq_mul_inv] at hl
    linarith only [hl]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h1, one_mul] at h
  have hu := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hb.le)
  rw [mul_inv_cancel₀ hb.ne'] at hu
  linarith only [h,hu]

structure Comparison (ι α : Type*) where
  s : Finset (ι → α)
  e : Finset (ι → α)
  sub : e ⊆ s
  p : (ι → α) → ℝ
  q : (ι → α) → ℝ
  hp : ∀ x ∈ s, 0 < p x
  hq : ∀ x ∈ e, 0 < q x
  hp1 : ∑ x ∈ s, p x = 1
  hq1 : ∑ x ∈ e, q x = 1

namespace Comparison

variable {ι α : Type*} (c : Comparison ι α)

def entropy (t : Finset ι) : ℝ :=
  ∑ x ∈ c.e, c.q x * Real.log (mass c.q c.e t x / c.q x)

def kl (t : Finset ι) : ℝ :=
  ∑ x ∈ c.e, c.q x * Real.log (mass c.q c.e t x / mass c.p c.s t x)

theorem entropy_nonneg (t : Finset ι) : 0 ≤ c.entropy t := by
  refine sum_nonneg fun x hx => mul_nonneg (c.hq x hx).le (Real.log_nonneg ?_)
  exact (one_le_div (c.hq x hx)).mpr (le_mass (fun y hy => (c.hq y hy).le) t hx)

theorem entropy_le [Fintype α] [Nonempty α] (t : Finset ι) :
    c.entropy t ≤ t.card * Real.log (Fintype.card α) := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Real.log_pow]
  refine log_bound c.hq c.hq1 (pow_pos hc t.card)
    (fun x => mass c.q c.e t x / c.q x)
    (fun x hx => div_pos (mass_pos c.hq t hx) (c.hq x hx)) ?_
  calc
    _ = ∑ x ∈ c.e, (fun _ => (1 : ℝ)) x * mass c.q c.e t x := by
      refine sum_congr rfl fun x hx => ?_
      rw [mul_div_cancel₀ _ (c.hq x hx).ne', one_mul]
    _ = _ := mass_swap _ _ _ _ _
    _ ≤ ∑ x ∈ c.e, c.q x * (Fintype.card α : ℝ) ^ t.card := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (c.hq x hx).le
      rw [mass, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast fiber_card c.e t x
    _ = _ := by rw [← sum_mul, c.hq1, one_mul]

theorem kl_nonneg (t : Finset ι) : 0 ≤ c.kl t := by
  have h := log_bound c.hq c.hq1 zero_lt_one
    (fun x => mass c.p c.s t x / mass c.q c.e t x)
    (fun x hx => div_pos (mass_pos c.hp t (c.sub hx)) (mass_pos c.hq t hx))
  have hs : (∑ x ∈ c.e, c.q x * (mass c.p c.s t x / mass c.q c.e t x)) ≤ 1 := by
    calc
      _ = ∑ x ∈ c.e, (c.q x / mass c.q c.e t x) * mass c.p c.s t x := by
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := (mass_transfer_le c.hq (fun x hx => (c.hp x hx).le) t).trans c.hp1.le
  have he : (∑ x ∈ c.e, c.q x * Real.log (mass c.p c.s t x / mass c.q c.e t x)) =
      -c.kl t := by
    rw [kl, ← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hp := (mass_pos c.hp t (c.sub hx)).ne'
    have hq := (mass_pos c.hq t hx).ne'
    rw [Real.log_div hp hq, Real.log_div hq hp]
    ring
  have h' := h hs
  rw [he, Real.log_one] at h'
  exact neg_nonpos.mp h'

end Comparison
end DependentOverlaps.Reveal
