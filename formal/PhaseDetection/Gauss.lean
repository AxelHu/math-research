import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The three quadratic phases at a one-parameter test

All sums are unnormalized. The character is primitive; in particular this
applies to any nontrivial complex additive character of a finite field.
-/

open Finset AddChar MulChar

namespace PhaseDetection

variable {F : Type*} [Field F] [Fintype F]

/-- The one-variable quadratic exponential sum. -/
noncomputable def quadraticSum (ψ : AddChar F ℂ) (a : F) : ℂ :=
  ∑ x : F, ψ (a * x ^ 2)

@[simp]
theorem quadraticSum_zero (ψ : AddChar F ℂ) :
    quadraticSum ψ 0 = Fintype.card F := by
  simp [quadraticSum]

variable [DecidableEq F]

private noncomputable def chi (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (algebraMap ℤ ℂ)

private theorem chi_apply (a : F) :
    chi F a = (quadraticChar F a : ℂ) := by
  simp only [chi, ringHomComp_apply, eq_intCast]

private theorem chi_ne_one (hF : ringChar F ≠ 2) : chi F ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
  refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
  simp only [chi_apply, ha, Int.cast_neg, Int.cast_one]
  norm_num

private theorem quadraticSum_eq_shift (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    quadraticSum ψ a = gaussSum (chi F) (ψ.mulShift a) := by
  unfold quadraticSum
  rw [← sum_fiberwise univ (fun x : F => x ^ 2)]
  have fibers (b : F) :
      (∑ x : F with x ^ 2 = b, ψ (a * x ^ 2)) =
        chi F b * ψ.mulShift a b + ψ.mulShift a b := by
    have hc : ((univ.filter (fun x : F => x ^ 2 = b)).card : ℂ) =
        chi F b + 1 := by
      rw [chi_apply]
      have h := congrArg (fun n : ℤ => (n : ℂ)) (quadraticChar_card_sqrts hF b)
      simpa only [Set.toFinset_setOf, Int.cast_natCast, Int.cast_add, Int.cast_one] using h
    calc
      _ = ∑ x : F with x ^ 2 = b, ψ.mulShift a b := by
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2, AddChar.mulShift_apply]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc, add_mul, one_mul]
  simp_rw [fibers]
  rw [sum_add_distrib, AddChar.sum_eq_zero_of_ne_one (hψ ha), add_zero]
  rfl

theorem quadraticSum_eq (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    quadraticSum ψ a = (quadraticChar F a : ℂ) * quadraticSum ψ 1 := by
  rw [quadraticSum_eq_shift hF hψ ha, quadraticSum_eq_shift hF hψ one_ne_zero,
    AddChar.mulShift_one, ← chi_apply]
  have hs : chi F a * gaussSum (chi F) (ψ.mulShift a) = gaussSum (chi F) ψ :=
    gaussSum_mulShift _ _ (Units.mk0 a ha)
  have hsquare : chi F a ^ 2 = 1 := by
    rw [chi_apply, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one]
  rw [← hs, ← mul_assoc, ← sq, hsquare, one_mul]

theorem quadraticSum_one_sq (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    quadraticSum ψ 1 ^ 2 = (quadraticChar F (-1) : ℂ) * Fintype.card F := by
  rw [quadraticSum_eq_shift hF hψ one_ne_zero, AddChar.mulShift_one, ← chi_apply]
  exact gaussSum_sq (chi_ne_one hF) ((quadraticChar_isQuadratic F).comp _) hψ


theorem norm_quadraticSum_sq (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ‖quadraticSum ψ a‖ ^ 2 = Fintype.card F := by
  rw [quadraticSum_eq hF hψ ha, ← norm_pow, mul_pow, ← Int.cast_pow,
    quadraticChar_sq_one ha, Int.cast_one, one_mul, quadraticSum_one_sq hF hψ,
    norm_mul]
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) with h | h <;>
    simp [h]

theorem quadraticSum_ne_zero (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a : F) :
    quadraticSum ψ a ≠ 0 := by
  by_cases ha : a = 0
  · rw [ha, quadraticSum_zero]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  intro he
  have h := norm_quadraticSum_sq hF hψ ha
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero h.symm

theorem norm_quadraticSum_lt (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ‖quadraticSum ψ a‖ < ‖quadraticSum ψ 0‖ := by
  have hp : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_quadraticSum_sq hF hψ ha, quadraticSum_zero, Complex.norm_natCast, sq]
  exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hp) hp

/-- Taking the modulus leaves exactly the zero-versus-nonzero test. -/
theorem norm_quadraticSum_eq_iff (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a b : F) :
    ‖quadraticSum ψ a‖ = ‖quadraticSum ψ b‖ ↔ (a = 0 ↔ b = 0) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    exact iff_of_false (norm_quadraticSum_lt hF hψ hb).ne' (fun h => hb (h.mp rfl))
  by_cases hb : b = 0
  · subst b
    exact iff_of_false (norm_quadraticSum_lt hF hψ ha).ne (fun h => ha (h.mpr rfl))
  have hn : ‖quadraticSum ψ a‖ = ‖quadraticSum ψ b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_quadraticSum_sq hF hψ ha, norm_quadraticSum_sq hF hψ hb]
  simp [hn, ha, hb]

/-- Retaining the complex value recovers the entire quadratic character. -/
theorem quadraticSum_eq_iff (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a b : F) :
    quadraticSum ψ a = quadraticSum ψ b ↔ quadraticChar F a = quadraticChar F b := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    have hne := ne_of_apply_ne _ (norm_quadraticSum_lt hF hψ hb).ne'
    rw [iff_of_false hne]
    rw [quadraticChar_zero]
    exact Ne.symm (mt quadraticChar_eq_zero_iff.mp hb)
  by_cases hb : b = 0
  · subst b
    have hne := ne_of_apply_ne _ (norm_quadraticSum_lt hF hψ ha).ne
    rw [iff_of_false hne]
    rw [quadraticChar_zero]
    exact mt quadraticChar_eq_zero_iff.mp ha
  rw [quadraticSum_eq hF hψ ha, quadraticSum_eq hF hψ hb,
    mul_left_inj' (quadraticSum_ne_zero hF hψ 1), Int.cast_inj]

theorem quadraticSum_scale_eq_iff (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (a b : F) {c : F} (hc : c ≠ 0) :
    quadraticSum ψ (a * c) = quadraticSum ψ (b * c) ↔
      quadraticChar F a = quadraticChar F b := by
  rw [quadraticSum_eq_iff hF hψ, map_mul, map_mul,
    mul_left_inj' (mt quadraticChar_eq_zero_iff.mp hc)]

end PhaseDetection
