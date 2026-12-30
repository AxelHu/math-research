module
public import PriceMixed.Profile

@[expose] public section

/-!
# The exact equality case for a tested phase

A second difference is constant precisely when every third difference
in its last direction is trivial. All base points occur in the criterion.
No assumption on the order of the phase is used.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {W : Type*}

/-- Circle values expressed by their complex norms. -/
def Phase (f : W → ℂ) : Prop := ∀ x, ‖f x‖ = 1

theorem Phase.disk {f : W → ℂ} (hf : Phase f) : Disk f := fun x => (hf x).le

theorem mean_one [Fintype W] [Nonempty W] {a : W → ℝ}
    (ha : ∀ x, a x ≤ 1) (he : (𝔼 x, a x) = 1) (x : W) : a x = 1 := by
  have hs : (𝔼 x, (1 - a x)) = 0 := by
    rw [expect_sub_distrib, Fintype.expect_const, he, sub_self]
  have hm := (expect_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (ha i))).mp hs x (mem_univ x)
  exact (sub_eq_zero.mp hm).symm

theorem real_one {z : ℂ} (hz : ‖z‖ = 1) (he : z.re = 1) : z = 1 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply, he, one_mul, one_pow, add_eq_left] at h
  exact Complex.ext he (mul_self_eq_zero.mp h)

theorem phase_mean_pairs [Fintype W] [Nonempty W] {f : W → ℂ} (hf : Phase f)
    (hn : ‖𝔼 x, f x‖ = 1) (x y : W) : f x * conj (f y) = 1 := by
  let a := fun x y => (f x * conj (f y)).re
  have hp (u v : W) : ‖f u * conj (f v)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hf, hf, one_mul]
  have ha (u v : W) : a u v ≤ 1 := (Complex.re_le_norm _).trans (hp u v).le
  have he : (𝔼 u, 𝔼 v, a u v) = 1 := by
    unfold a
    simp_rw [← mean_re]
    rw [← norm_mean_sq_eq, hn, one_pow]
  have hx : (𝔼 v, a x v) = 1 := mean_one
    (fun u => expect_le univ_nonempty fun v _ => ha u v) he x
  exact real_one (hp x y) (mean_one (ha x) hx y)

variable [AddCommGroup W]

theorem Phase.diff {f : W → ℂ} (hf : Phase f) (r : W) : Phase (diff r f) := by
  intro x
  rw [Mixed.diff, norm_mul, Complex.norm_conj, hf, hf, one_mul]

theorem Phase.box {f : W → ℂ} (hf : Phase f) (r t : W) : Phase (box f r t) :=
  (hf.diff r).diff t

/-- Degree at most two, using multiplicative differences at every point. -/
def Quadratic (f : W → ℂ) : Prop := ∀ r t s x, diff s (box f r t) x = 1

theorem phase_constant {f : W → ℂ} (hf : Phase f)
    (h : ∀ s x, diff s f x = 1) (x : W) : f x = f 0 := by
  have h₁ := h x 0
  have h₂ := h 0 0
  simp only [diff, zero_add] at h₁ h₂
  have hz : f 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hf]; exact one_ne_zero)
  exact mul_right_cancel₀ (show conj (f 0) ≠ 0 from by simpa using hz)
    (h₁.trans h₂.symm)

variable [Fintype W]

theorem moment_eq_one_iff {f : W → ℂ} (hf : Phase f) :
    moment f = 1 ↔ Quadratic f := by
  constructor
  · intro hm r t s x
    have hr : (𝔼 t, row f r t) = 1 := mean_one
      (fun r => expect_le univ_nonempty fun t _ => row_le hf.disk r t) hm r
    have ht := mean_one (row_le hf.disk r) hr t
    exact phase_mean_pairs (hf.box r t) ht (x + s) x
  · intro h
    have he (r t : W) : row f r t = 1 := by
      have hrt := hf.box r t
      unfold row
      simp_rw [phase_constant hrt (h r t)]
      rw [Fintype.expect_const, hrt]
    simp only [moment, he, Fintype.expect_const]

theorem moment_lt_one {f : W → ℂ} (hf : Phase f) (h : ¬ Quadratic f) :
    moment f < 1 :=
  lt_of_le_of_ne (moment_le hf.disk) (mt (moment_eq_one_iff hf).mp h)

end
end PhasePrices.Mixed
