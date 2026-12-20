import EntropyTangents.Frequencies
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-! Fourier orthogonality before passing from the finite fibers to
probability measures. The character can be any primitive complex root. -/

noncomputable section

namespace EntropyTangents

open Finset
open scoped ComplexConjugate

variable {P : ℕ} {ζ : ℂ}

theorem norm_square (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.sq_norm, Complex.mul_conj]

theorem root_reduce (hr : IsPrimitiveRoot ζ P) (m : ℕ) :
    ζ ^ (m % P) = ζ ^ m := by
  calc
    ζ ^ (m % P) = ζ ^ (m % P) * (ζ^P)^(m/P) := by rw [hr.pow_eq_one, one_pow, mul_one]
    _ = ζ ^ m := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem root_mean (hr : IsPrimitiveRoot ζ P) {m : ℕ} (hm : ¬ P ∣ m) :
    ∑ r ∈ range P, (ζ^m)^r = 0 := by
  have he := geom_sum_mul (ζ^m) P
  rw [pow_right_comm, hr.pow_eq_one, one_pow, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right
    (sub_ne_zero.mpr (fun h => hm ((hr.pow_eq_one_iff_dvd m).mp h)))

theorem root_inner (hP : 0 < P) (hr : IsPrimitiveRoot ζ P) (hζ : ‖ζ‖ = 1)
    (m n : ℕ) :
    (∑ r ∈ range P, (ζ^m)^r * conj ((ζ^n)^r)) =
      if m % P = n % P then (P : ℂ) else 0 := by
  have unit (k : ℕ) : ζ^k * conj (ζ^k) = 1 := by
    rw [← norm_square, norm_pow, hζ, one_pow]
    norm_num
  have identity : (ζ^m * conj (ζ^n) = 1) ↔ m % P = n % P := by
    constructor
    · intro h
      have hm : ζ^m = ζ^n := by
        calc
          _ = ζ^m * (ζ^n * conj (ζ^n)) := by rw [unit, mul_one]
          _ = ζ^m * conj (ζ^n) * ζ^n := by ring
          _ = ζ^n := by rw [h, one_mul]
      exact hr.pow_inj (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)
        (by rw [root_reduce hr, root_reduce hr, hm])
    · intro h
      have hm : ζ^m = ζ^n := by rw [← root_reduce hr m, h, root_reduce hr]
      rw [hm, unit]
  have hc : (∑ r ∈ range P, (ζ^m)^r * conj ((ζ^n)^r)) =
      ∑ r ∈ range P, (ζ^m * conj (ζ^n))^r := by
    exact sum_congr rfl fun r _ => by rw [mul_pow, map_pow]
  rw [hc]
  split_ifs with he
  · rw [identity.mpr he]
    simp
  · have h₁ : (ζ^m * conj (ζ^n))^P = 1 := by
      rw [mul_pow, pow_right_comm ζ m P, ← map_pow, pow_right_comm ζ n P,
        hr.pow_eq_one, one_pow, one_pow, map_one, one_mul]
    have hg := geom_sum_mul (ζ^m * conj (ζ^n)) P
    rw [h₁, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right
      (sub_ne_zero.mpr (fun h => he (identity.mp h)))

theorem expand_norm {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ((‖∑ i ∈ s, g i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, g i * conj (g j) := by
  rw [norm_square, map_sum, sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_sum]

/-- A finite Gram identity. The sum is over ordered pairs, including
the diagonal. This form also works with repeated frequencies. -/
theorem gram {ι : Type*} (hP : 0 < P) (hr : IsPrimitiveRoot ζ P) (hζ : ‖ζ‖ = 1)
    (s : Finset ι) (f : ι → ℕ) (z : ι → ℂ) :
    ((∑ r ∈ range P, ‖∑ i ∈ s, z i * (ζ^(f i))^r‖^2 : ℝ) : ℂ) =
      (P : ℂ) * ∑ i ∈ s, ∑ j ∈ s with f j % P = f i % P, z i * conj (z j) := by
  simp only [Complex.ofReal_sum, expand_norm]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = z i * conj (z j) * (∑ r ∈ range P, (ζ^(f i))^r * conj ((ζ^(f j))^r)) := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [map_mul]
      ring
    _ = _ := by
      rw [root_inner hP hr hζ]
      by_cases he : f i % P = f j % P
      · rw [if_pos he, if_pos he.symm, mul_comm]
      · rw [if_neg he, if_neg (Ne.symm he), mul_zero, mul_zero]

/-- Parseval after collecting the terms in each residue class. -/
theorem residue_parseval {ι : Type*}
    (hP : 0 < P) (hr : IsPrimitiveRoot ζ P) (hζ : ‖ζ‖ = 1)
    (s : Finset ι) (f : ι → ℕ) (z : ι → ℂ) :
    (∑ r ∈ range P, ‖∑ i ∈ s, z i * (ζ^(f i))^r‖^2) =
      (P : ℝ) * ∑ a ∈ range P, ‖∑ i ∈ s with f i % P = a, z i‖^2 := by
  apply Complex.ofReal_injective
  rw [gram hP hr hζ]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, expand_norm]
  congr 1
  let g (i : ι) := f i % P
  let v (i : ι) := ∑ j ∈ s with g j = g i, z i * conj (z j)
  have hm : ∀ i ∈ s, g i ∈ range P := fun i _ => mem_range.mpr (Nat.mod_lt _ hP)
  calc
    _ = ∑ a ∈ range P, ∑ i ∈ s with g i = a, v i :=
      (sum_fiberwise_of_maps_to hm v).symm
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      refine sum_congr rfl fun i hi => ?_
      unfold v g
      rw [(mem_filter.mp hi).2]

end EntropyTangents
