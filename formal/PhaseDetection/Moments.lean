import PhaseDetection.Gauss
import PhaseDetection.Refinement
import Mathlib.Data.Fintype.Pi

/-!
# From a matched table to a complex moment

The convention here includes the state normalization. A test with
copy index I has bidegree (|I|,|I|). Its coefficient a specifies the
phase aQ relative to a fixed quadratic form Q.
-/

open Finset AddChar

namespace PhaseDetection

open Refinement

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype I] [Fintype V]

/-- The sum over the matching space, normalized by the number of possible
ordered input tables. -/
noncomputable def moment (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) (a : F) : ℂ := by
  classical
  exact (∑ z : {z : Tables I V // Match L π τ z.1 z.2},
    ψ (a * defect Q z.val.1 z.val.2)) / (Fintype.card V : ℂ) ^ Fintype.card I

/-- A difference of moments forces an actual nonzero table defect. -/
theorem witness_of_moment_ne {L : J → V →ₗ[F] F} {Q : QuadraticForm F V}
    {π τ : J → Equiv.Perm I} {ψ : AddChar F ℂ} {a b : F}
    (h : moment L Q π τ ψ a ≠ moment L Q π τ ψ b) :
    ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0 := by
  classical
  by_contra hn
  apply h
  unfold moment
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have he : defect Q z.val.1 z.val.2 = 0 :=
    by_contradiction fun hne => hn ⟨_, _, z.property, hne⟩
  rw [he, mul_zero, mul_zero]

variable [Fintype F]

/-- A one-parameter parametrization of all solutions evaluates the
normalized moment on the entire scalar line. -/
theorem moment_of_parametrization {L : J → V →ₗ[F] F} {Q : QuadraticForm F V}
    {π ρ : J → Equiv.Perm I} {c : F}
    (e : (V × F) ≃ {z : Tables I V // Match L π ρ z.1 z.2})
    (hq : ∀ wt, defect Q (e wt).val.1 (e wt).val.2 = c * wt.2 ^ 2)
    (ψ : AddChar F ℂ) (a : F) :
    moment L Q π ρ ψ a =
      Fintype.card V * quadraticSum ψ (a * c) / (Fintype.card V : ℂ) ^ Fintype.card I := by
  classical
  unfold moment
  congr 1
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [hq, ← mul_assoc]
  rw [sum_const, card_univ, nsmul_eq_mul]
  rfl

variable [DecidableEq F] [Fintype J]

/-- The refined moment distinguishes exactly the quadratic character of
the scalar, including the zero class. No extra copies are used. -/
theorem rank_one_moment (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (hdet : ∃ X Y, Match L π τ X Y ∧ defect Q X Y ≠ 0) :
    ∃ (ρ : J → Equiv.Perm I) (c : F), c ≠ 0 ∧
      (∀ X Y, Match L π ρ X Y → Match L π τ X Y) ∧
      (∀ a, moment L Q π ρ ψ a =
        Fintype.card V * quadraticSum ψ (a * c) / (Fintype.card V : ℂ) ^ Fintype.card I) ∧
      ∀ a b, moment L Q π ρ ψ a = moment L Q π ρ ψ b ↔
        quadraticChar F a = quadraticChar F b := by
  obtain ⟨ρ, c, e, hc, hold, hq⟩ := rank_one_refinement L Q π τ hinj hsep hdet
  have he := moment_of_parametrization e hq ψ
  refine ⟨ρ, c, hc, hold, he, fun a b => ?_⟩
  have hv : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he a, he b, div_left_inj' (pow_ne_zero _ hv), mul_right_inj' hv,
    quadraticSum_scale_eq_iff hF hψ a b hc]

omit [Fintype F] [DecidableEq F] [Fintype J] in
/-- A nonzero square can always be absorbed by scaling both tables. -/
theorem moment_square_scale (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) (a : F) {t : F} (ht : t ≠ 0) :
    moment L Q π τ ψ (a * t ^ 2) = moment L Q π τ ψ a := by
  classical
  unfold moment
  congr 1
  let e : matchingSpace L π τ ≃ matchingSpace L π τ := Equiv.smulRight ht
  refine Fintype.sum_equiv e _ _ fun z => ?_
  change ψ _ = ψ (a * defect Q (t • z.val.1) (t • z.val.2))
  rw [defect_scale]
  congr 1
  ring

omit [Fintype J] in
theorem moment_of_char_eq (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) {a b : F}
    (he : quadraticChar F a = quadraticChar F b) :
    moment L Q π τ ψ a = moment L Q π τ ψ b := by
  by_cases hb : b = 0
  · have ha := quadraticChar_eq_zero_iff.mp (he.trans (quadraticChar_eq_zero_iff.mpr hb))
    rw [ha, hb]
  have ha : a ≠ 0 := fun h =>
    hb (quadraticChar_eq_zero_iff.mp (he.symm.trans (quadraticChar_eq_zero_iff.mpr h)))
  have hratio := div_ne_zero ha hb
  have hone : quadraticChar F (a / b) = 1 := by
    apply mul_right_cancel₀ (mt quadraticChar_eq_zero_iff.mp hb)
    rw [← map_mul, div_mul_cancel₀ a hb, one_mul, he]
  obtain ⟨t, ht⟩ := (isSquare_iff_exists_sq _).mp
    ((quadraticChar_one_iff_isSquare hratio).mp hone)
  have ht₀ : t ≠ 0 := by
    rintro rfl
    simp [ht] at hratio
  have hab : a = b * t ^ 2 := by rw [← ht, mul_div_cancel₀ a hb]
  rw [hab, moment_square_scale L Q π τ ψ b ht₀]

/-- For any prescribed first permutation family, the order needed to
separate different character classes is exactly the order needed for a
nonzero table defect. The copy index and first permutations are unchanged. -/
theorem fixed_first_separation_iff (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π : J → Equiv.Perm I) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    (a b : F) :
    (∃ τ, moment L Q π τ ψ a ≠ moment L Q π τ ψ b) ↔
      quadraticChar F a ≠ quadraticChar F b ∧
        ∃ X Y, Match L π π X Y ∧ defect Q X Y ≠ 0 := by
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨X, Y, hm, hn⟩ := witness_of_moment_ne h
    refine ⟨fun he => h (moment_of_char_eq L Q π τ ψ he), X, Y, ?_, hn⟩
    exact fun j i => ⟨(hm j i).1, (hm j i).1⟩
  · rintro ⟨hne, hdet⟩
    obtain ⟨ρ, _, _, _, _, h⟩ := rank_one_moment L Q π π hF hψ hinj hsep hdet
    exact ⟨ρ, fun he => hne ((h a b).mp he)⟩

end PhaseDetection
