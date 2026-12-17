import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Real.Basic

/-!
Connector gauges on the enlarged clock graph. In the final identity
the common front padding drops out, leaving the conjugate of a loop
commutator, despite noncommuting rotations.
-/

namespace ResonantClocks

variable {G S : Type*} [Group G]

theorem gauged_edge (K : Subgroup G) (a u b c : G)
    (h₁ : a*b ∈ K) (h₂ : a*u*c ∈ K) : b⁻¹*u*c ∈ K := by
  have h := K.mul_mem (K.inv_mem h₁) h₂
  convert h using 1
  group

def walk (U : S → S → G) (i : S) : List S → G
  | [] => 1
  | j::s => U i j * walk U j s

def finish (i : S) : List S → S
  | [] => i
  | j::s => finish j s

theorem gauged_path (U : S → S → G) (b : S → G) (i : S) (s : List S) :
    walk (fun j k => (b j)⁻¹ * U j k * b k) i s =
    (b i)⁻¹ * walk U i s * b (finish i s) := by
  induction s generalizing i with
  | nil => simp [walk,finish]
  | cons j s ih =>
      simp only [walk,finish,ih]
      group

theorem terminal_coset {H : Type*} [Group H] (q : G →* H) {g g' b c u : G}
    (h : q (g*b) = q (g'*b)) : q (g*u*c) = q (g'*u*c) := by
  simp only [map_mul] at h ⊢
  rw [mul_right_cancel h]

/-- Swap two loops; total edge length, path probability and the
conjugating connector stay fixed. -/
theorem bridge_move {A : Type*} (rot : A → G) (w : A → ℝ)
    (front x y back : List A) :
    let v := front ++ x ++ y ++ back
    let v' := front ++ y ++ x ++ back
    let X := (x.map rot).prod
    let Y := (y.map rot).prod
    let B := (back.map rot).prod
    v.length = v'.length ∧ (v.map w).prod = (v'.map w).prod ∧
      (v.map rot).prod⁻¹ * (v'.map rot).prod = B⁻¹ * (Y⁻¹ * X⁻¹ * Y * X) * B := by
  simp only [List.length_append, List.map_append, List.prod_append]
  exact ⟨by omega, by ac_rfl, by group⟩

end ResonantClocks
