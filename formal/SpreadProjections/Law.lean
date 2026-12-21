import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Normed.Module.Basic

/-! Finite, real-valued probabilities. Events need no decidability declarations. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law

variable {Ω H ι : Type*} [Fintype Ω] (μ : Law Ω)

def mass (A : Ω → Prop) : ℝ := ∑ x, if A x then μ.w x else 0

theorem mass_nonneg (A : Ω → Prop) : 0 ≤ μ.mass A := by
  apply sum_nonneg
  intro x _
  split
  · exact μ.nonneg x
  · exact le_rfl

theorem mass_true : μ.mass (fun _ => True) = 1 := by
  simp [mass, μ.total]

theorem mass_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    μ.mass A ≤ μ.mass B := by
  apply sum_le_sum
  intro x _
  by_cases hA : A x
  · simp [hA, h x hA]
  · simp only [if_neg hA]
    split
    · exact μ.nonneg x
    · exact le_rfl

theorem mass_congr {A B : Ω → Prop} (h : ∀ x, A x ↔ B x) :
    μ.mass A = μ.mass B := by
  rw [show A = B from funext fun x => propext (h x)]

theorem mass_le_one (A : Ω → Prop) : μ.mass A ≤ 1 := by
  rw [← μ.mass_true]
  exact μ.mass_mono fun _ _ => trivial

theorem mass_or (A B : Ω → Prop) :
    μ.mass (fun x => A x ∨ B x) ≤ μ.mass A + μ.mass B := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB, μ.nonneg x]

theorem mass_cover (A : Ω → Prop) (s : Finset ι) (E : ι → Ω → Prop)
    (hc : ∀ x, A x → ∃ i ∈ s, E i x) : μ.mass A ≤ ∑ i ∈ s, μ.mass (E i) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have hn (i : ι) (_ : i ∈ s) : 0 ≤ if E i x then μ.w x else 0 := by
    split
    · exact μ.nonneg x
    · exact le_rfl
  by_cases hx : A x
  · obtain ⟨i, hi, he⟩ := hc x hx
    simpa only [if_pos hx, if_pos he] using
      (single_le_sum hn hi : (if E i x then μ.w x else 0) ≤ _)
  · simpa only [if_neg hx] using sum_nonneg hn

theorem mass_partition [Fintype H] (ℓ : Ω → H) (A : Ω → Prop) :
    μ.mass A = ∑ h, μ.mass (fun x => ℓ x = h ∧ A x) := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : A x <;> simp [hx]

/-- A bound on each history extends to any union of histories. -/
theorem restrict_history [Fintype H] (ℓ : Ω → H) (A E : Ω → Prop) (c : ℝ)
    (ha : ∀ x y, ℓ x = ℓ y → A x → A y)
    (hb : ∀ h, μ.mass (fun x => ℓ x = h ∧ E x) ≤ c * μ.mass (fun x => ℓ x = h)) :
    μ.mass (fun x => A x ∧ E x) ≤ c * μ.mass A := by
  rw [μ.mass_partition ℓ, μ.mass_partition ℓ A, mul_sum]
  refine sum_le_sum fun h _ => ?_
  by_cases hs : ∃ x, ℓ x = h ∧ A x
  · obtain ⟨x, hx, hxA⟩ := hs
    have hf (y) (hy : ℓ y = h) : A y := ha x y (hx.trans hy.symm) hxA
    rw [μ.mass_congr (B := fun y => ℓ y = h ∧ E y)
        (fun y => ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, hf y h.1,h.2⟩⟩),
      μ.mass_congr (A := fun y => ℓ y = h ∧ A y) (B := fun y => ℓ y = h)
        (fun y => ⟨fun h => h.1, fun h => ⟨h,hf y h⟩⟩)]
    exact hb h
  · have he (x) : ¬(ℓ x = h ∧ A x) := fun h => hs ⟨x,h⟩
    simp only [← and_assoc, he, false_and]
    simp [mass]

end Law
end SpreadProjections
