module
public import PriceMixed.Degree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# A rank bound for a bicharacter against two separated factors

The row coefficient map B has values in an arbitrary vector space Z.
An injective linear map into the dual of Y evaluates these coefficients.
This keeps the rank in the conclusion equal to the rank of B itself.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Module
open scoped BigOperators ComplexConjugate

variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module K X] [Module K Y] [Module K Z]

/-- A nontrivial additive character in complex coordinates. -/
structure Character (χ : K → ℂ) : Prop where
  phase : Phase χ
  add : ∀ a b, χ (a + b) = χ a * χ b
  nontrivial : ∃ t, χ t ≠ 1

section Orthogonality
variable [Fintype X] [Fintype Y]

/-- Outside the kernel, a translation in Y multiplies the entire
difference average by a nonidentity phase. -/
theorem orthogonal {χ : K → ℂ} (hχ : Character χ)
    {E : Z →ₗ[K] (Y →ₗ[K] K)} (he : Function.Injective E)
    (B : X →ₗ[K] Z) (f : X → ℂ) {u : X} (hu : u ∉ B.ker) :
    (𝔼 z : X × Y, diff (u, 0) (fun w => f w.1 * χ (E (B w.1) w.2)) z) = 0 := by
  obtain ⟨c, hc⟩ := hχ.nontrivial
  have hn : E (B u) ≠ 0 := fun h => hu (LinearMap.mem_ker.mpr (he (h.trans (map_zero E).symm)))
  obtain ⟨y, hy⟩ := LinearMap.surjective_iff_ne_zero.mpr hn c
  let g (z : X × Y) := diff (u, 0) (fun w => f w.1 * χ (E (B w.1) w.2)) z
  have hm (z : X × Y) : g (z + (0, y)) = χ c * g z := by
    have hnorm : χ (E (B z.1) y) * conj (χ (E (B z.1) y)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hχ.phase, one_pow, Complex.ofReal_one]
    simp only [g, diff, Prod.fst_add, Prod.snd_add, add_zero, map_add,
      LinearMap.add_apply, hy, hχ.add, map_mul]
    linear_combination
      (f (z.1 + u) * χ (E (B z.1) z.2) * χ (E (B u) z.2) * χ c *
       conj (f z.1) * conj (χ (E (B z.1) z.2))) * hnorm
  have hs : χ c * (𝔼 z, g z) = 1 * (𝔼 z, g z) := by
    rw [mul_expect, one_mul]
    exact (expect_congr rfl fun z _ => (hm z).symm).trans (mean_shift g (0, y))
  by_contra h
  exact hc (mul_right_cancel₀ h hs)

/-- The separated-factor average is at most the square root of the
kernel density. The two finite groups can have different sizes. -/
theorem cross_density {χ : K → ℂ} (hχ : Character χ)
    {E : Z →ₗ[K] (Y →ₗ[K] K)} (he : Function.Injective E)
    (B : X →ₗ[K] Z) [Fintype B.ker]
    {f : X → ℂ} {g : Y → ℂ} (hf : Disk f) (hg : Disk g) :
    ‖𝔼 z : X × Y, g z.2 * (f z.1 * χ (E (B z.1) z.2))‖ ^ 2 ≤
      (Fintype.card B.ker : ℝ) / Fintype.card X := by
  classical
  let H (z : X × Y) := f z.1 * χ (E (B z.1) z.2)
  have hh : Disk H := (hf.comp Prod.fst).mul
    (hχ.phase.disk.comp (fun z : X × Y => E (B z.1) z.2))
  have hi (z : X × Y) (u : X) :
      (g ∘ Prod.snd) (z + (AddMonoidHom.inl X Y) u) = (g ∘ Prod.snd) z := by
    change g (z.2 + 0) = g z.2
    rw [add_zero]
  refine (shift_bound (AddMonoidHom.inl X Y) (hg.comp Prod.snd) hi H).trans ?_
  rw [mean_re]
  calc
    _ ≤ 𝔼 u : X, if u ∈ B.ker then (1 : ℝ) else 0 := by
      refine expect_le_expect fun u _ => ?_
      change (𝔼 z, diff (u, 0) H z).re ≤ _
      by_cases hu : u ∈ B.ker
      · rw [ite_eq_left hu]
        exact (Complex.re_le_norm _).trans ((hh.diff (u, 0)).mean)
      · rw [ite_eq_right hu]
        unfold H
        rw [orthogonal hχ he B f hu, Complex.zero_re]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, sum_boole]
      congr 2
      exact (Fintype.card_subtype (fun u => u ∈ B.ker)).symm

/-- The squared modulus times the field size raised to the actual
linear rank is at most one. -/
theorem cross_rank [Fintype K] {χ : K → ℂ} (hχ : Character χ)
    {E : Z →ₗ[K] (Y →ₗ[K] K)} (he : Function.Injective E)
    (B : X →ₗ[K] Z)
    {f : X → ℂ} {g : Y → ℂ} (hf : Disk f) (hg : Disk g) :
    ‖𝔼 z : X × Y, g z.2 * (f z.1 * χ (E (B z.1) z.2))‖ ^ 2 *
      (Fintype.card K : ℝ) ^ finrank K B.range ≤ 1 := by
  classical
  let _ : Fintype B.ker := Fintype.ofFinite _
  refine (mul_le_mul_of_nonneg_right (cross_density hχ he B hf hg)
    (by positivity : (0 : ℝ) ≤ Fintype.card K ^ finrank K B.range)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  have heq : Fintype.card B.ker * Fintype.card K ^ finrank K B.range = Fintype.card X := by
    rw [Module.card_eq_pow_finrank (K := K) (V := B.ker),
      Module.card_eq_pow_finrank (K := K) (V := X), mul_comm, ← pow_add,
      B.finrank_range_add_finrank_ker]
  exact_mod_cast heq.le

end Orthogonality
end
end PhasePrices.Mixed
