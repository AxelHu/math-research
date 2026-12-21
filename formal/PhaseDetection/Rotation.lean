import PhaseDetection.Moments
import PhaseDetection.Mixing
import Mathlib.Tactic.Module

/-!
# Grouped powers and a rotation of two copies

Scaling a quadratic form by a nonzero field element preserves the squares
of all its complex permutation moments. This holds even without the
hypothesis on disjoint readout supports.
-/

open Finset AddChar

namespace PhaseDetection

open Refinement

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Mix a pair of rows without changing which readouts match. -/
def rotate (s t : F) (z : V × V) : V × V :=
  (s • z.1 + t • z.2, (-t) • z.1 + s • z.2)

theorem rotate_apply (Q : QuadraticForm F V) (s t : F) (x y : V) :
    Q (rotate s t (x, y)).1 + Q (rotate s t (x, y)).2 =
      (s ^ 2 + t ^ 2) * (Q x + Q y) := by
  simp only [rotate, QuadraticMap.map_add Q, Q.map_smul, Q.polar_smul_left,
    Q.polar_smul_right, smul_eq_mul]
  ring

theorem recover_rotate {s t : F} (h : s ^ 2 + t ^ 2 ≠ 0) (z : V × V) :
    (s ^ 2 + t ^ 2)⁻¹ • rotate s (-t) (rotate s t z) = z := by
  have he : rotate s (-t) (rotate s t z) = (s ^ 2 + t ^ 2) • z := by
    ext <;> simp only [rotate, Prod.smul_fst, Prod.smul_snd] <;> module
  rw [he, inv_smul_smul₀ h]

variable [Fintype F] [Fintype V]

/-- The exponential sum of an arbitrary quadratic form. -/
noncomputable def formSum (Q : QuadraticForm F V) (ψ : AddChar F ℂ) (a : F) : ℂ :=
  ∑ z : V, ψ (a * Q z)

omit [Fintype F] in
private theorem formSum_prod (Q : QuadraticForm F V) (ψ : AddChar F ℂ) (a : F) :
    formSum Q ψ a ^ 2 = ∑ z : V × V, ψ (a * (Q z.1 + Q z.2)) := by
  rw [Fintype.sum_prod_type, sq, formSum, sum_mul_sum]
  simp only [mul_add, AddChar.map_add_eq_mul]

/-- Every nonzero scale gives the same squared exponential sum. -/
theorem formSum_square (Q : QuadraticForm F V) (ψ : AddChar F ℂ) {a : F}
    (ha : a ≠ 0) : formSum Q ψ a ^ 2 = formSum Q ψ 1 ^ 2 := by
  obtain ⟨s, t, hst⟩ := Mixing.sum_two_squares a
  have hn := hst.symm ▸ ha
  have hi : Function.Injective (rotate (V := V) s t) :=
    Function.LeftInverse.injective
      (g := fun z => (s ^ 2 + t ^ 2)⁻¹ • rotate s (-t) z) (recover_rotate hn)
  let e := Equiv.ofBijective (rotate s t) ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  rw [formSum_prod, formSum_prod]
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨x,y⟩
  change ψ (a * (Q x + Q y)) =
    ψ (1 * (Q (rotate s t (x, y)).1 + Q (rotate s t (x, y)).2))
  rw [one_mul, rotate_apply, hst]

open scoped Classical

variable {I J : Type*} [Fintype I]


/-- The restricted form lives on the actual linear space of all solutions. -/
def restrictedDefect (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) : QuadraticForm F (matchingSpace L π τ) :=
  (defectForm I Q).comp (matchingSpace L π τ).subtype

omit [Fintype F] in
theorem moment_eq_formSum (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) (a : F) :
    moment L Q π τ ψ a =
      formSum (restrictedDefect L Q π τ) ψ a /
        (Fintype.card V : ℂ) ^ Fintype.card I := by
  unfold moment formSum
  congr 1
  refine Fintype.sum_equiv (Equiv.refl (matchingSpace L π τ)) _ _ fun z => ?_
  rw [← defectForm_apply Q z.val]
  rfl

/-- All moment squares agree at nonzero coefficients, for every wiring. -/
theorem moment_square (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    moment L Q π τ ψ a ^ 2 = moment L Q π τ ψ b ^ 2 := by
  rw [moment_eq_formSum, moment_eq_formSum, div_pow, div_pow,
    formSum_square _ ψ ha, formSum_square _ ψ hb]

theorem norm_moment_eq (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖moment L Q π τ ψ a‖ = ‖moment L Q π τ ψ b‖ := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (moment_square L Q π τ ψ ha hb) with he | he
  · rw [he]
  · rw [he, norm_neg]

theorem even_moment_eq (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : Even n) :
    moment L Q π τ ψ a ^ n = moment L Q π τ ψ b ^ n := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (moment_square L Q π τ ψ ha hb) with he | he
  · rw [he]
  · rw [he, hn.neg_pow]

/-- No odd power can erase a difference between two nonzero scales. -/
theorem odd_moment_eq_iff (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : Odd n) :
    moment L Q π τ ψ a ^ n = moment L Q π τ ψ b ^ n ↔
      moment L Q π τ ψ a = moment L Q π τ ψ b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (moment_square L Q π τ ψ ha hb) with he | he
  · rw [he]
    exact iff_of_true rfl rfl
  rw [he, hn.neg_pow, neg_eq_self, neg_eq_self]
  obtain ⟨k, rfl⟩ := hn
  exact ⟨eq_zero_of_pow_eq_zero, fun h => by rw [h, pow_succ, mul_zero]⟩

theorem fixed_first_odd_separation_iff [DecidableEq F] [Fintype J] (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π : J → Equiv.Perm I) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hsep : ∀ u v, (∀ j, L j u * L j v = 0) → Q (u + v) = Q u + Q v)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : Odd n) :
    (∃ τ, moment L Q π τ ψ a ^ n ≠ moment L Q π τ ψ b ^ n) ↔
      quadraticChar F a ≠ quadraticChar F b ∧
        ∃ X Y, Match L π π X Y ∧ defect Q X Y ≠ 0 := by
  rw [← fixed_first_separation_iff L Q π hF hψ hinj hsep a b]
  exact exists_congr fun τ => (odd_moment_eq_iff L Q π τ ψ ha hb hn).not

end PhaseDetection
