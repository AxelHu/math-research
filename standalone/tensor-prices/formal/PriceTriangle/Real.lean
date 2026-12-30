module
public import PriceTriangle.Cuts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite real cut weights

All cuts of a finite configuration can be grouped by their incidences.
Each of the three lists records a subspace for each incidence and a
nonnegative real weight. The proof uses integer flags after rounding
the weights up on an arbitrarily fine mesh.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Finset Module

variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A finite list of weighted cuts, padded by zero weights if necessary. -/
structure Charges (K V J : Type*) [Field K] [AddCommGroup V] [Module K V] where
  space : J → Submodule K V
  mass : J → ℝ
  nonneg : ∀ j, 0 ≤ mass j

namespace Charges

variable (A : Charges K V J)

/-- Total real weight on a chosen sublist. -/
def weight (s : Finset J) : ℝ := ∑ j ∈ s, A.mass j

/-- Integer approximation to a cut mass. -/
def units (m : ℕ) (j : J) : ℕ := ⌈(m : ℝ) * A.mass j⌉₊

theorem units_lower (m : ℕ) (s : Finset J) :
    (m : ℝ) * A.weight s ≤ ↑(∑ j ∈ s, A.units m j) := by
  rw [weight,mul_sum,Nat.cast_sum]
  exact sum_le_sum fun j _ => Nat.le_ceil _

variable [Fintype J]

/-- Rank charge integrated over the list. -/
def cost : ℝ := ∑ j, A.mass j * (finrank K (A.space j) : ℝ)

/-- A bound for the rounding error, independent of the mesh. -/
def excess : ℝ := ∑ j, (finrank K (A.space j) : ℝ)

theorem units_upper (m : ℕ) :
    (↑(∑ j, A.units m j * finrank K (A.space j)) : ℝ) ≤
      m * A.cost + A.excess := by
  rw [cost,excess,mul_sum,← sum_add_distrib,Nat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Nat.cast_mul, ← mul_assoc, ← add_one_mul]
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (A.nonneg j)
  exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h).le (Nat.cast_nonneg _)

variable [FiniteDimensional K V]

theorem build (m N : ℕ) :
    ∃ P : Flag K V, (P.cost N : ℝ) ≤ m * A.cost + A.excess ∧
      ∀ t : Finset J, ∀ x : V, (∀ j ∈ t, x ∈ A.space j) →
        x ∈ P (min N (∑ j ∈ t, A.units m j)) := by
  obtain ⟨P,hP,hmem⟩ := Flag.collect A.space (A.units m) univ N
  refine ⟨P,?_ ,fun t => hmem _ (subset_univ t)⟩
  exact le_trans (Nat.cast_le.mpr hP) (A.units_upper m)

end Charges

theorem remove_rounding {x y c : ℝ} (h : ∀ m : ℕ, m * x ≤ m * y + c) : x ≤ y := by
  by_contra! hn
  obtain ⟨m,hm⟩ := exists_nat_gt (c / (x - y))
  have h₀ := (div_lt_iff₀ (sub_pos.mpr hn)).mp hm
  linarith [h m]

variable [Fintype J] [FiniteDimensional K V]
  {G I : Type*} [CommMonoid G] [Fintype I]

/-- Arbitrary real cut weights. For each reading the total weight of
the cuts charging one of its three coefficients must be at least κ.
Lists are independent, with a common finite index set for convenience.
The target form need not be nondegenerate. -/
theorem weighted_cuts (Ω : V →ₗ[K] Dual K V) (a b : I → Dual K V)
    (g : I → K → G) (u v w : V → G)
    (detect : ∀ x y, Balanced (factors a b g u v w) x y → Ω x y = 0)
    (A B C : Charges K (Dual K V) J) (κ : ℝ)
    (cover : ∀ i, ∃ s t l : Finset J, κ ≤ A.weight s + B.weight t + C.weight l ∧
      (∀ j ∈ s, a i ∈ A.space j) ∧ (∀ j ∈ t, b i ∈ B.space j) ∧
      (∀ j ∈ l, a i - b i ∈ C.space j)) :
    κ * (finrank K Ω.range : ℝ) ≤ 2 * (A.cost + B.cost + C.cost) := by
  apply remove_rounding (c := 2 * (A.excess + B.excess + C.excess))
  intro m
  let N := ⌈(m : ℝ) * κ⌉₊
  obtain ⟨P,hP,p⟩ := A.build m N
  obtain ⟨Q,hQ,q⟩ := B.build m N
  obtain ⟨R,hR,r⟩ := C.build m N
  have hc : ∀ i, ∃ j k l : ℕ, N ≤ j+k+l ∧
      a i ∈ P j ∧ b i ∈ Q k ∧ a i - b i ∈ R l := by
    intro i
    obtain ⟨s,t,l,hκ,ha,hb,hd⟩ := cover i
    refine ⟨_,_,_,?_, p s _ ha, q t _ hb, r l _ hd⟩
    have hn : N ≤ (∑ j ∈ s, A.units m j) + (∑ j ∈ t, B.units m j) +
        (∑ j ∈ l, C.units m j) := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add,Nat.cast_add]
      apply (mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg m)).trans
      rw [mul_add,mul_add]
      exact add_le_add (add_le_add (A.units_lower m s) (B.units_lower m t)) (C.units_lower m l)
    omega
  have h := three_flags Ω a b g u v w detect P Q R N hc
  have h' : (N : ℝ) * (finrank K Ω.range : ℝ) ≤
      2 * ((P.cost N : ℝ) + Q.cost N + R.cost N) := by exact_mod_cast h
  have he : (m : ℝ) * κ * (finrank K Ω.range : ℝ) ≤ (N : ℝ) * (finrank K Ω.range : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  linarith only [hP,hQ,hR,h',he]

end PhasePrices.Triangle
