import PlaneDiagonals.AllCliques

/-! The two top support patterns. The hypothesis on twice the number
of arguments avoids division by two. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : ι → ℕ} {P : Graph ι → Prop}

theorem even_support (h k q : ℕ) (he : Fintype.card ι = h + k + 3)
    (hq : 2 * q = (k + 1) * (k + 2))
    (R : Rules (2 * h + 2) a P) (T : Total a P (mass (Fintype.card ι) q)) :
    (∀ i, a i = 0) ∧ (∀ B : Finset ι, B.card = h + 1 → ∀ g, UnionStars 2 B g → P g) := by
  apply Top.all (S := mass (Fintype.card ι) q)
  refine ⟨R, T, Or.inl rfl, ?_⟩
  have hq' : 2 * (q : ℤ) = ((k : ℤ) + 1) * (k + 2) := by exact_mod_cast hq
  rw [balance, mass, he, hq']
  push_cast
  ring

theorem odd_support (h n q : ℕ) (he : Fintype.card ι = h + 2 * n + 3)
    (hq : 2 * q + 1 = (2 * n + 1)^2)
    (R : Rules (2 * h + 3) a P) (T : Total a P (mass (Fintype.card ι) q)) :
    (∀ i, a i = 0) ∧ (∀ B : Finset ι, B.card = h + 1 → ∀ g, UnionStars 3 B g → P g) := by
  apply Top.all (S := mass (Fintype.card ι) q)
  refine ⟨R, T, Or.inr ⟨rfl, n, by omega⟩, ?_⟩
  have hq' : 2 * (q : ℤ) + 1 = (2 * (n : ℤ) + 1)^2 := by exact_mod_cast hq
  rw [balance, mass, he, show 2 * (q : ℤ) = _ from eq_sub_of_add_eq hq']
  push_cast
  ring

end PlaneDiagonals
