import PhaseDetection.Rotation
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank and absolute moments

Character orthogonality gives the exact squared norm on the entire
matching space. This also identifies the first detection order.
-/

open scoped Classical
open Finset AddChar
open scoped ComplexConjugate
namespace PhaseDetection
open Refinement

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem zero_on_radical (Q : QuadraticForm F V) (hF : ringChar F ≠ 2)
    {x : V} (hx : x ∈ Q.polarBilin.ker) : Q x = 0 := by
  have h : QuadraticMap.polar Q x x = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hx) x
  rw [Q.polar_self, two_smul, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Ring.two_ne_zero hF)

variable [Fintype V]

private theorem linear_sum_zero (l : V →ₗ[F] F) (hl : l ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ∑ y : V, ψ (l y) = 0 := by
  have hex : ∃ y, l y ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨y, hy⟩ := hex
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp (hψ hy)
  change ∑ y, ψ.compAddMonoidHom l.toAddMonoidHom y = 0
  apply AddChar.sum_eq_zero_of_ne_one
  apply AddChar.ne_one_iff.mpr
  refine ⟨a • y, ?_⟩
  change ψ (l (a • y)) ≠ 1
  rw [map_smul, smul_eq_mul, mul_comm]
  exact ha

private theorem translated_sum (Q : QuadraticForm F V) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (x : V) :
    ∑ y : V, ψ (Q (x + y) - Q y) =
      if x ∈ Q.polarBilin.ker then (Fintype.card V : ℂ) else 0 := by
  have h (y : V) : Q (x + y) - Q y = Q x + Q.polarBilin x y := by
    rw [QuadraticMap.map_add Q]
    change Q x + Q y + Q.polarBilin x y - Q y = _
    ring
  simp_rw [h, AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum]
  split_ifs with hx
  · rw [zero_on_radical Q hF hx, LinearMap.mem_ker.mp hx]
    simp
  · rw [linear_sum_zero _ (mt LinearMap.mem_ker.mpr hx) hψ, mul_zero]

variable [Fintype F]

theorem formSum_norm_sq (Q : QuadraticForm F V) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖formSum Q ψ 1‖ ^ 2 =
      (Fintype.card Q.polarBilin.ker : ℝ) * Fintype.card V := by
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp only [formSum, one_mul, map_sum, ← AddChar.map_neg_eq_conj, sum_mul_sum,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  calc
    _ = ∑ x : V, ∑ y : V, ψ (Q (x + y) - Q y) := by
      rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun x y => ψ (Q (x + y) - Q y))]
      refine sum_congr rfl fun y _ => ?_
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x => ψ (Q x - Q y))).symm
    _ = _ := by
      simp_rw [translated_sum Q hF hψ]
      rw [← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]

/-- The rank of the polar form counts precisely the loss in squared
absolute value, relative to the trivial phase. -/
theorem formSum_rank (Q : QuadraticForm F V) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖formSum Q ψ 1‖ ^ 2 *
      (Fintype.card F : ℝ) ^ Module.finrank F Q.polarBilin.range =
      ‖formSum Q ψ 0‖ ^ 2 := by
  have he : formSum Q ψ 0 = Fintype.card V := by simp [formSum]
  have hc : (Fintype.card F : ℝ) ^ Module.finrank F Q.polarBilin.range *
      (Fintype.card Q.polarBilin.ker : ℝ) = Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := F) (V := Q.polarBilin.ker),
      Module.card_eq_pow_finrank (K := F) (V := V)]
    simp only [Nat.cast_pow, ← pow_add, Q.polarBilin.finrank_range_add_finrank_ker]
  rw [formSum_norm_sq Q hF hψ, he, Complex.norm_natCast, mul_comm,
    ← mul_assoc, hc, sq]

theorem formSum_zero_iff (Q : QuadraticForm F V) (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖formSum Q ψ 1‖ = ‖formSum Q ψ 0‖ ↔ ∀ x, Q x = 0 := by
  constructor
  · intro he x
    by_contra hx
    have ht : Q.polarBilin.ker ≠ ⊤ :=
      fun h => hx (zero_on_radical Q hF (h.symm ▸ Submodule.mem_top : x ∈ Q.polarBilin.ker))
    have hlt : Fintype.card Q.polarBilin.ker < Fintype.card V := by
      rw [Module.card_eq_pow_finrank (K := F) (V := Q.polarBilin.ker),
        Module.card_eq_pow_finrank (K := F) (V := V)]
      exact Nat.pow_lt_pow_right Fintype.one_lt_card (Submodule.finrank_lt ht)
    have hv : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hl : (Fintype.card Q.polarBilin.ker : ℝ) * Fintype.card V <
        (Fintype.card V : ℝ) ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hv
    rw [← formSum_norm_sq Q hF hψ, he, show formSum Q ψ 0 = Fintype.card V by
      simp [formSum], Complex.norm_natCast] at hl
    exact (lt_irrefl _ hl)
  · intro he
    simp [formSum, he]

variable {J I : Type*} [Fintype I]

theorem moment_rank (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    ‖moment L Q π τ ψ 1‖ ^ 2 *
      (Fintype.card F : ℝ) ^ Module.finrank F (restrictedDefect L Q π τ).polarBilin.range =
      ‖moment L Q π τ ψ 0‖ ^ 2 := by
  rw [moment_eq_formSum, moment_eq_formSum, norm_div, norm_div, div_pow, div_pow,
    div_mul_eq_mul_div, formSum_rank _ hF hψ]

/-- The individual moment already certifies nonvanishing of the defect,
before altering any second permutations. -/
theorem norm_moment_eq_unphased_iff (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    ‖moment L Q π τ ψ 1‖ = ‖moment L Q π τ ψ 0‖ ↔
      ∀ X Y, Match L π τ X Y → defect Q X Y = 0 := by
  have hpos : ‖(Fintype.card V : ℂ) ^ Fintype.card I‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [moment_eq_formSum, moment_eq_formSum, norm_div, norm_div,
    div_left_inj' hpos, formSum_zero_iff _ hF hψ]
  constructor
  · intro h X Y hm
    rw [← defectForm_apply Q (X,Y)]
    exact h ⟨(X,Y), hm⟩
  · intro h z
    change defectForm I Q z.val = 0
    rw [defectForm_apply]
    exact h _ _ z.property

theorem moment_eq_unphased_iff (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    moment L Q π τ ψ 1 = moment L Q π τ ψ 0 ↔
      ∀ X Y, Match L π τ X Y → defect Q X Y = 0 := by
  constructor
  · intro he
    exact (norm_moment_eq_unphased_iff L Q π τ hF hψ).mp (congrArg norm he)
  · intro h
    by_contra hn
    obtain ⟨X, Y, hm, hx⟩ := witness_of_moment_ne hn
    exact hx (h X Y hm)

end PhaseDetection
