import PhaseDetection.MDSFrame
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-!
# The three-row permutation

At the anchor the permutation is the identity. At any other column we
match the input sum to the surviving entry of the first pair and the
output sum to the surviving entry of the second pair. This permutation
is fixed independently of the two scalar parameters.
-/

namespace PhaseDetection.MDS

open Refinement Finset
open scoped Classical

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {d : ℕ} {j : J}

namespace Frame

/-- Swap positions one and two when the first summand is known to vanish. -/
noncomputable def order (P : Frame L d j) (i : J) : Equiv.Perm (Fin 3) :=
  if i ∈ P.U then Equiv.swap 1 2 else Equiv.refl _

/-- A single fixed permutation family for this comparison of partitions. -/
noncomputable def perm (P R : Frame L d j) (i : J) : Equiv.Perm (Fin 3) :=
  if i = j then Equiv.refl _ else (P.order i).trans ((Equiv.swap 0 1).trans (R.order i))

def input (P R : Frame L d j) (s t : F) : Fin 3 → V :=
  ![s • P.a + t • P.b, s • R.a, t • R.b]

/-- The base table, with arbitrary scalar parameters and no translation. -/
theorem matched (P R : Frame L d j) (s t : F) :
    Match L (P.perm R) (P.perm R) (P.input R s t) (R.input P s t) := by
  intro i k
  suffices L i (R.input P s t k) = L i (P.input R s t (P.perm R i k)) from ⟨this, this⟩
  by_cases hij : i = j
  · subst i
    fin_cases k <;> simp [input, perm, P.ua, P.ub, R.ua, R.ub]
  by_cases hp : i ∈ P.U
  · have hp' := P.za i hp
    by_cases hr : i ∈ R.U
    · have hr' := R.za i hr
      fin_cases k <;> simp [input, perm, order, hij, hp, hr, hp', hr', Equiv.swap_apply_def]
    · have hr' := R.zb i hij hr
      fin_cases k <;> simp [input, perm, order, hij, hp, hr, hp', hr', Equiv.swap_apply_def]
  · have hp' := P.zb i hij hp
    by_cases hr : i ∈ R.U
    · have hr' := R.za i hr
      fin_cases k <;> simp [input, perm, order, hij, hp, hr, hp', hr', Equiv.swap_apply_def]
    · have hr' := R.zb i hij hr
      fin_cases k <;> simp [input, perm, order, hij, hp, hr, hp', hr', Equiv.swap_apply_def]

/-- The difference of the two polar responses at the anchor. -/
def delta (P R : Frame L d j) (Q : QuadraticForm F V) : F :=
  Q.polarBilin P.a P.b - Q.polarBilin R.a R.b

theorem response (P R : Frame L d j) (Q : QuadraticForm F V) (s t : F) :
    defect Q (P.input R s t) (R.input P s t) = P.delta R Q * (s*t) := by
  simp only [defect, Fin.sum_univ_three, input, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    QuadraticMap.map_add Q, Q.polar_smul_left,
    Q.polar_smul_right, smul_eq_mul, delta, QuadraticMap.polarBilin_apply_apply]
  ring

theorem perm_anchor (P R : Frame L d j) (i : Fin 3) : P.perm R j i = i := by
  simp [perm]

theorem perm_a (P R : Frame L d j) {i : J} (hi : i ∈ P.U) : P.perm R i 2 = 0 := by
  have hne : i ≠ j := fun he => P.miss (he ▸ hi)
  by_cases hr : i ∈ R.U <;> simp [perm, order, hne, hi, hr, Equiv.swap_apply_def]

theorem perm_b (P R : Frame L d j) {i : J} (hne : i ≠ j) (hi : i ∉ P.U) :
    P.perm R i 1 = 0 := by
  by_cases hr : i ∈ R.U <;> simp [perm, order, hne, hi, hr, Equiv.swap_apply_def]

theorem perm_c (P R : Frame L d j) {i : J} (hi : i ∈ R.U) : P.perm R i 0 = 2 := by
  have hne : i ≠ j := fun he => R.miss (he ▸ hi)
  by_cases hp : i ∈ P.U <;> simp [perm, order, hne, hi, hp, Equiv.swap_apply_def]

theorem perm_e (P R : Frame L d j) {i : J} (hne : i ≠ j) (hi : i ∉ R.U) :
    P.perm R i 0 = 1 := by
  by_cases hp : i ∈ P.U <;> simp [perm, order, hne, hi, hp, Equiv.swap_apply_def]

end Frame

end PhaseDetection.MDS
