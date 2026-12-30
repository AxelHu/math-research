module
public import PriceTransfer.Fourier

@[expose] public section

/-!
# The Hilbert boundary via random coset averages

A mask is an additive map into the physical group. Its domain is
sampled uniformly, so no injectivity of a parametrization is needed.
The resulting averaging operator retains precisely the frequencies
annihilating the image. A finite weighted family of masks can be used
to dominate a prescribed Fourier multiplier.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {X Y : Type*} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]

/-- Uniform conditional average over the coset through a point. -/
def slice (u : Y →+ X) (f : X → ℂ) (x : X) := 𝔼 y, f (x + u y)

/-- Spectral weight of the coset average. -/
def keep (u : Y →+ X) (χ : Dual X) := ‖𝔼 y, χ (u y)‖ ^ 2

omit [Fintype X] in
lemma keep_eq (u : Y →+ X) (χ : Dual X)
    [Decidable (∀ y, χ (u y) = 1)] :
    keep u χ = if ∀ y, χ (u y) = 1 then 1 else 0 := by
  classical
  have he : χ.compAddMonoidHom u = 0 ↔ ∀ y, χ (u y) = 1 := by
    constructor
    · intro h y
      exact congrArg (fun t : Dual Y => t y) h
    · intro h
      exact AddChar.ext _ _ h
  change ‖𝔼 y, χ.compAddMonoidHom u y‖ ^ 2 = _
  rw [AddChar.expect_eq_ite]
  by_cases h : ∀ y, χ (u y) = 1 <;> simp [he, h]

lemma slice_multiplier (u : Y →+ X) (f : X → ℂ) :
    slice u f = multiplier (fun χ => 𝔼 y, χ (u y)) f := by
  funext x
  unfold multiplier
  rw [show slice u f x = 𝔼 y, ∑ χ, fourier f χ * χ (x + u y) from by simp [slice, inversion]]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro χ _
  simp only [AddChar.map_add_eq_mul, expect_mul]
  apply expect_congr rfl
  intro y _
  ring

lemma slice_energy (u : Y →+ X) (f : X → ℂ) :
    ∑ χ, keep u χ * ‖fourier f χ‖ ^ 2 = 𝔼 x, ‖slice u f x‖ ^ 2 := by
  rw [slice_multiplier, multiplier_energy]
  rfl

/-- Invariance under a translation passes through a multiplier. -/
lemma multiplier_invariant (m : Dual X → ℂ) (f : X → ℂ)
    {a : X} (h : ∀ x, f (x + a) = f x) (x : X) :
    multiplier m f (x + a) = multiplier m f x := by
  have he (χ : Dual X) : fourier f χ * χ a = fourier f χ := by
    rw [fourier, expect_mul]
    refine Fintype.expect_equiv (Equiv.subRight a) _ _ fun t => ?_
    change f t * χ (-t) * χ a = f (t - a) * χ (-(t - a))
    rw [show f (t - a) = f t from (h (t - a)).symm.trans (by rw [sub_add_cancel]),
      mul_assoc, ← AddChar.map_add_eq_mul, neg_sub, neg_add_eq_sub]
  apply sum_congr rfl
  intro χ _
  rw [AddChar.map_add_eq_mul, mul_comm (χ x), ← mul_assoc, mul_assoc (m χ), he]

variable {S : Type*} [Fintype S]
    {Y' : S → Type*} [∀ s, AddCommGroup (Y' s)] [∀ s, Fintype (Y' s)]

/-- Weighted coefficient mass from a finite random-mask domination. -/
theorem random_masks (u : ∀ s, Y' s →+ X) (p : S → ℝ)
    (m : Dual X → ℂ) (f : X → ℂ)
    (hm : ∀ χ, ‖m χ‖ ^ 2 ≤ ∑ s, p s * keep (u s) χ) :
    (𝔼 x, ‖multiplier m f x‖ ^ 2) ≤ 𝔼 x, ∑ s, p s * ‖slice (u s) f x‖ ^ 2 := by
  rw [multiplier_energy, expect_sum_comm]
  refine (sum_le_sum fun χ _ =>
    mul_le_mul_of_nonneg_right (hm χ) (sq_nonneg ‖fourier f χ‖)).trans ?_
  simp only [sum_mul, ← mul_expect, ← slice_energy]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => by simp only [mul_sum, mul_assoc])

/-- A conditional second-moment estimate controls a whole layer,
regardless of the previous comparison function. -/
theorem layer_energy (u : ∀ s, Y' s →+ X) (p : S → ℝ)
    (m : Dual X → ℂ) (F D : X → ℂ) (C : ℝ)
    (hm : ∀ χ, ‖m χ‖ ^ 2 ≤ ∑ s, p s * keep (u s) χ)
    (hD : ∀ s y x, D (x + u s y) = D x)
    (hF : ∀ x, ∑ s, p s * ‖slice (u s) F x‖ ^ 2 ≤ C) :
    (𝔼 x, ‖multiplier m (fun y => F y * D y) x‖ ^ 2) ≤ C * 𝔼 x, ‖D x‖ ^ 2 := by
  refine (random_masks u p m _ hm).trans ?_
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  have he (s : S) : slice (u s) (fun y => F y * D y) x = slice (u s) F x * D x := by
    simp only [slice, hD, expect_mul]
  simp only [he, norm_mul, mul_pow, ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hF x) (sq_nonneg _)

end
end PhasePrices.Transfer
