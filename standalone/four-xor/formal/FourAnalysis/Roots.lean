module

public import FourAnalysis.Angle
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Normalized roots of unity in genuine quadratic inversion

The order bound is the exponent in odd order and twice the exponent
in general. This normalization does not change the correlation norm.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate


variable {W : Type*} [AddCommGroup W] {q : W → ℂ} {m C : ℕ}

/-- Normalize the constant phase at zero. -/
def based (q : W → ℂ) (x : W) : ℂ := q x * conj (q 0)

lemma Quadratic.based_zero (hq : Quadratic q) : based q 0 = 1 :=
  unit_mul_conj (hq.1 _)

lemma Quadratic.based_quadratic (hq : Quadratic q) : Quadratic (based q) := by
  have hu : ‖conj (q 0)‖ = 1 := by rw [Complex.norm_conj, hq.1]
  apply hq.mul (r := fun _ => conj (q 0))
  refine ⟨fun _ => hu, ?_⟩
  intro a b c z
  simp only [diff, unit_mul_conj hu, map_one, one_mul]

lemma based_corr [Fintype W] (hq : Quadratic q) (f : W → ℂ) :
    ‖𝔼 x, f x * conj (based q x)‖ = ‖𝔼 x, f x * conj (q x)‖ := by
  simp only [based, map_mul, Complex.conj_conj, ← mul_assoc, ← expect_mul, norm_mul,
    hq.1, mul_one]

lemma Quadratic.based_add (hq : Quadratic q) (x y : W) :
    based q (x+y) = based q x * based q y * phase (polar hq x y) := by
  have h := recover_diff (unit_diff hq.1 x) y 0
  rw [zero_add, ← phase_polar hq] at h
  rw [add_comm, based, ← recover_diff hq.1 x y, ← h, diff, zero_add, based, based]
  ring

lemma phase_nsmul (n : ℕ) (u : UnitAddCircle) : phase (n • u) = phase u ^ n := by
  induction n with
  | zero => rw [zero_smul, phase_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, phase_add, ih, pow_succ]

lemma Quadratic.based_nsmul (hq : Quadratic q) (x : W) (n : ℕ) :
    based q (n • x) = based q x ^ n * phase (polar hq x x) ^ n.choose 2 := by
  induction n with
  | zero => simp [hq.based_zero]
  | succ n ih =>
    rw [succ_nsmul, hq.based_add, ih, polar_symm hq (n • x), map_nsmul, phase_nsmul,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_succ, pow_add]
    ring

theorem Quadratic.based_roots (hq : Quadratic q) (he : ∀ x : W, m • x = 0) (x : W) :
    based q x ^ (2*m) = 1 ∧ (Odd m → based q x ^ m = 1) := by
  have h := hq.based_nsmul x m
  rw [he, hq.based_zero] at h
  have hp : phase (polar hq x x) ^ m = 1 := by
    rw [← phase_nsmul, ← map_nsmul, he, map_zero, phase_zero]
  have hd : m ∣ 2 * m.choose 2 := by rw [Nat.two_mul_choose_two]; exact dvd_mul_right _ _
  constructor
  · have h' := congrArg (fun z : ℂ => z^2) h
    rw [one_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm (m.choose 2)] at h'
    obtain ⟨r,hr⟩ := hd
    rwa [hr,pow_mul _ m r,hp,one_pow,mul_one,eq_comm] at h'
  · intro ho
    obtain ⟨r,hr⟩ := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd
    rwa [hr, pow_mul, hp, one_pow, mul_one, eq_comm] at h

theorem Inverse.roots [Fintype W] (inv : Inverse W C) (he : ∀ x : W, m • x = 0)
    {f : W → ℂ} (hf : Bounded f) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hu : δ ^ 8 ≤ U3Power f) :
    ∃ q : W → ℂ, Quadratic q ∧ q 0 = 1 ∧
      (∀ x, q x ^ (2*m) = 1 ∧ (Odd m → q x ^ m = 1)) ∧
      δ ^ C ≤ ‖𝔼 z, f z * conj (q z)‖ := by
  obtain ⟨q,hq,h⟩ := inv f hf δ hd hd' hu
  exact ⟨based q, hq.based_quadratic, hq.based_zero, hq.based_roots he,
    (based_corr hq f).symm ▸ h⟩

end
end FourAnalysis
