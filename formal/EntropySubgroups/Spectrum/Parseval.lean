import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary control of a finite Fourier spectrum

Characters here are complex and all sums are unnormalized. The loss in
one translated intersection is exactly half of the corresponding Fourier
energy weighted by squared chord length, after dividing by the group order.
-/

noncomputable section

open Finset
open scoped Pointwise ComplexConjugate

namespace EntropySubgroups.Spectrum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Squared modulus of the unnormalized character sum on B. -/
def mass (B : Finset G) (ψ : AddChar G ℂ) : ℝ := ‖∑ x ∈ B, ψ x‖ ^ 2

omit [Fintype G] in
theorem mass_nonneg (B : Finset G) (ψ : AddChar G ℂ) : 0 ≤ mass B ψ := sq_nonneg _

theorem mass_le (B : Finset G) (ψ : AddChar G ℂ) : mass B ψ ≤ (B.card : ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])

variable [DecidableEq G]

private theorem paired (U B : Finset G) :
    ∑ ψ : AddChar G ℂ, ((∑ x ∈ U, ψ x) * conj (∑ y ∈ B, ψ y)).re =
      (Fintype.card G : ℝ) * (U ∩ B).card := by
  have h : ∑ ψ : AddChar G ℂ, (∑ x ∈ U, ψ x) * conj (∑ y ∈ B, ψ y) =
      ∑ x ∈ U, ∑ y ∈ B, ∑ ψ : AddChar G ℂ, ψ (x - y) := by
    simp only [map_sum, sum_mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [← Complex.re_sum, h]
  simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, sum_ite_eq, ← sum_filter,
    filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  simp [mul_comm]

theorem sum_mass (B : Finset G) :
    ∑ ψ : AddChar G ℂ, mass B ψ = (Fintype.card G : ℝ) * B.card := by
  simpa only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    inter_self, mass] using paired B B

private theorem translated (B : Finset G) (d : G) :
    ∑ ψ : AddChar G ℂ, (ψ d).re * mass B ψ =
      (Fintype.card G : ℝ) * ((B.image (· + d)) ∩ B).card := by
  rw [← paired]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_image (add_left_injective d).injOn]
  simp only [AddChar.map_add_eq_mul, ← sum_mul]
  rw [mul_comm _ (ψ d), mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal,
    Complex.normSq_eq_norm_sq]
  rfl

omit [DecidableEq G] in
private theorem chord (ψ : AddChar G ℂ) (d : G) :
    ‖ψ d - 1‖^2 = 2 - 2 * (ψ d).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, ψ.norm_apply]
  simp
  ring

/-- A small expansion by D controls the weighted energy of every d in D. -/
theorem boundary_energy {B D : Finset G} {δ : ℝ}
    (h0 : (0 : G) ∈ D) (hb : ((B + D).card : ℝ) ≤ (1 + δ) * B.card)
    {d : G} (hd : d ∈ D) :
    ∑ ψ : AddChar G ℂ, ‖ψ d - 1‖^2 * mass B ψ ≤
      2 * δ * ((Fintype.card G : ℝ) * B.card) := by
  let U := B.image (· + d)
  have hcard : U.card = B.card := card_image_of_injective B (add_left_injective d)
  have hinc : U ∪ B ⊆ B + D := by
    intro z hz
    rcases mem_union.mp hz with hu | hu
    · obtain ⟨b, hb', rfl⟩ := mem_image.mp hu
      exact add_mem_add hb' hd
    · exact mem_add.mpr ⟨z, hu, 0, h0, add_zero z⟩
  have hu : ((U ∪ B).card : ℝ) ≤ (1+δ)*B.card :=
    le_trans (by exact_mod_cast card_le_card hinc) hb
  have hi : ((U ∪ B).card : ℝ) + (U ∩ B).card = B.card + (B.card : ℝ) := by
    exact_mod_cast (card_union_add_card_inter U B).trans (by rw [hcard])
  have hh : B.card - ((U ∩ B).card : ℝ) ≤ δ * B.card := by linarith only [hu, hi]
  calc
    _ = ∑ ψ : AddChar G ℂ, (2 * mass B ψ - 2 * ((ψ d).re * mass B ψ)) := by
      refine sum_congr rfl fun ψ _ => ?_
      rw [chord]
      ring
    _ = 2 * (Fintype.card G : ℝ) * (B.card - ((U ∩ B).card : ℝ)) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_mass, translated]
      unfold U
      ring
    _ ≤ 2 * (Fintype.card G : ℝ) * (δ * B.card) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end EntropySubgroups.Spectrum
