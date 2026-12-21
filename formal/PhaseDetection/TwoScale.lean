import PhaseDetection.Moments
import PhaseDetection.Mixing
import Mathlib.Tactic.Module

/-!
# Two copies cannot separate nonzero scalar coefficients

More generally the result holds whenever each individual permutation is
an involution. Mix the two tables at every row by the same symmetric
two-by-two matrix. The matching equations survive because the permutation
is its own inverse. The defect scales by the determinant of the matrix.
No joint injectivity, hiddenness or primitivity assumption is needed.
-/

namespace PhaseDetection

open Refinement

variable {F V I J : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace TwoScale

def mix (a b : F) (X Y : I → V) : I → V := a • X + b • Y

/-- Mixing the two sides respects any involutive readout permutation. -/
theorem preserve_column (a b : F) {l : V →ₗ[F] F} {σ : Equiv.Perm I}
    (hs : Function.Involutive σ) {X Y : I → V} (hm : ∀ i, l (Y i) = l (X (σ i))) (i : I) :
    l (mix a b Y X i) = l (mix a b X Y (σ i)) := by
  simp only [mix, Pi.add_apply, Pi.smul_apply, map_add, map_smul, hm, hs i]

theorem preserve (a b : F) {L : J → V →ₗ[F] F} {π τ : J → Equiv.Perm I}
    (hp : ∀ j, Function.Involutive (π j)) (ht : ∀ j, Function.Involutive (τ j))
    {X Y : I → V} (hm : Match L π τ X Y) : Match L π τ (mix a b X Y) (mix a b Y X) := by
  intro j i
  exact ⟨preserve_column a b (hp j) (fun k => (hm j k).1) i,
    preserve_column a b (ht j) (fun k => (hm j k).2) i⟩

theorem recover (a b : F) (X Y : I → V) :
    mix a (-b) (mix a b X Y) (mix a b Y X) = (a^2 - b^2) • X := by
  unfold mix
  module

theorem row_defect (Q : QuadraticForm F V) (a b : F) (x y : V) :
    Q (a • x + b • y) - Q (a • y + b • x) = (a^2-b^2) * (Q x - Q y) := by
  simp only [QuadraticMap.map_add Q, Q.polar_smul_left, Q.polar_smul_right,
    Q.map_smul, smul_eq_mul]
  rw [QuadraticMap.polar_comm Q y x]
  ring

theorem scaled [Fintype I] (Q : QuadraticForm F V) (a b : F) (X Y : I → V) :
    defect Q (mix a b X Y) (mix a b Y X) = (a^2-b^2) * defect Q X Y := by
  simp only [defect, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact row_defect Q a b (X i) (Y i)

/-- In odd characteristic any scalar can be realized as the determinant. -/
theorem difference_of_squares (h2 : (2 : F) ≠ 0) (r : F) :
    ∃ a b : F, a^2 - b^2 = r := by
  refine ⟨(r+1)/2, (r-1)/2, ?_⟩
  field_simp
  ring

/-- In characteristic two the same conclusion holds for finite fields. -/
theorem difference_of_squares_finite [Fintype F] (r : F) :
    ∃ a b : F, a^2 - b^2 = r := by
  by_cases h2 : (2 : F) = 0
  · obtain ⟨a, b, he⟩ := Mixing.sum_two_squares r
    have neg : -(b^2) = b^2 := by
      apply neg_eq_of_add_eq_zero_left
      rw [← two_mul, h2, zero_mul]
    exact ⟨a, b, by rw [sub_eq_add_neg, neg, he]⟩
  · exact difference_of_squares h2 r

/-- Every permutation of zero, one or two indices is an involution. -/
theorem involutive {k : ℕ} (hk : k ≤ 2) (σ : Equiv.Perm (Fin k)) :
    Function.Involutive σ := by
  intro i
  by_cases hi : σ i = i
  · rw [hi, hi]
  have hn : σ (σ i) ≠ σ i := σ.injective.ne hi
  omega

end TwoScale

open TwoScale

variable [Fintype I] [Fintype V]

/-- A symmetric mixing matrix of nonzero determinant gives a bijective
change of variables in the normalized moment. -/
theorem moment_involution_mix (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ)
    (hp : ∀ j, Function.Involutive (π j)) (ht : ∀ j, Function.Involutive (τ j))
    (a b c : F) (hne : a^2 - b^2 ≠ 0) :
    moment L Q π τ ψ (c * (a^2-b^2)) = moment L Q π τ ψ c := by
  classical
  let E := matchingSpace L π τ
  let go : E → E := fun z =>
    ⟨(mix a b z.val.1 z.val.2, mix a b z.val.2 z.val.1), preserve a b hp ht z.property⟩
  have inj : Function.Injective go := by
    intro x y he
    have left := congrArg (fun z : E => mix a (-b) z.val.1 z.val.2) he
    have right := congrArg (fun z : E => mix a (-b) z.val.2 z.val.1) he
    simp only [go, recover] at left right
    exact Subtype.ext (Prod.ext (smul_right_injective _ hne left) (smul_right_injective _ hne right))
  let e := Equiv.ofBijective go ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  unfold moment
  congr 1
  refine Fintype.sum_equiv e _ _ fun z => ?_
  change ψ _ = ψ (c * defect Q (mix a b z.val.1 z.val.2) (mix a b z.val.2 z.val.1))
  rw [scaled, mul_assoc]

/-- Every pair of nonzero coefficients agrees for any two families
of involutions over a finite field, including characteristic two. -/
theorem moment_involution_scale [Fintype F] (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ)
    (hp : ∀ j, Function.Involutive (π j)) (ht : ∀ j, Function.Involutive (τ j))
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    moment L Q π τ ψ a = moment L Q π τ ψ b := by
  obtain ⟨u, v, hu⟩ := difference_of_squares_finite (a / b)
  have eq := moment_involution_mix L Q π τ ψ hp ht u v b (by rw [hu]; exact div_ne_zero ha hb)
  rwa [hu, mul_div_cancel₀ _ hb] at eq

/-- Up to two copies, arbitrary paired permutations have equal moments
at all nonzero coefficients over a field of odd characteristic. -/
theorem moment_small_scale {k : ℕ} (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm (Fin k)) (ψ : AddChar F ℂ) (hF : ringChar F ≠ 2) (hk : k ≤ 2)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    moment L Q π τ ψ a = moment L Q π τ ψ b := by
  obtain ⟨u, v, hu⟩ := difference_of_squares (Ring.two_ne_zero hF) (a / b)
  have eq := moment_involution_mix L Q π τ ψ (fun j => involutive hk (π j))
    (fun j => involutive hk (τ j)) u v b (by rw [hu]; exact div_ne_zero ha hb)
  rwa [hu, mul_div_cancel₀ _ hb] at eq

/-- The finite-field statement does not need a characteristic restriction. -/
theorem moment_small_scale_finite [Fintype F] {k : ℕ} (L : J → V →ₗ[F] F)
    (Q : QuadraticForm F V) (π τ : J → Equiv.Perm (Fin k)) (ψ : AddChar F ℂ)
    (hk : k ≤ 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    moment L Q π τ ψ a = moment L Q π τ ψ b :=
  moment_involution_scale L Q π τ ψ (fun j => involutive hk (π j))
    (fun j => involutive hk (τ j)) ha hb

end PhaseDetection
