module
public import CommutingLifts.CumulantsPick

/-!
# A unit transfer preserving both prescribed margins
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

namespace Pick
variable {A : Board a τ} {j i u : Fin n} (p : Pick A j i u)

def tick (i j r b : Fin n) : ℕ := if r = i then if b = j then 1 else 0 else 0

theorem rows_tick (i j r : Fin n) :
    ∑ b, tick i j r b = if r = i then 1 else 0 := by
  by_cases h : r = i <;> simp [tick,h]

theorem cols_tick (i j b : Fin n) :
    ∑ r, tick i j r b = if b = j then 1 else 0 := by simp [tick]

def move (A : Board a τ) (j i u r b : Fin n) :=
  A.2.cell r b - tick i j r b + tick u j r b

include p

theorem balance (r b : Fin n) :
    move A j i u r b + tick i j r b = A.2.cell r b + tick u j r b := by
  have h : tick i j r b ≤ A.2.cell r b := by
    by_cases er : r = i
    · subst r
      by_cases eb : b = j
      · subst b
        simp [tick]
        exact p.pos
      · simp [tick,eb]
    · simp [tick,er]
  unfold move
  omega

theorem move_rows : Fits a (A.1 * swap i u) (fun r => ∑ b, move A j i u r b) := by
  intro r
  dsimp only
  have he := sum_congr (s₁ := univ) rfl fun b _ => p.balance r b
  rw [sum_add_distrib,sum_add_distrib,rows_tick,rows_tick] at he
  have hr := A.2.row r
  have h := p.prev
  have hne := p.ne
  rw [Perm.mul_apply]
  by_cases hi : r = i
  · subst r
    rw [swap_apply_left]
    simp only [ite_true,ite_eq_right hne] at he
    omega
  by_cases hu : r = u
  · subst r
    rw [swap_apply_right]
    simp only [ite_true,ite_eq_right hi] at he
    omega
  rw [swap_apply_of_ne_of_ne hi hu]
  simp only [ite_eq_right hi,ite_eq_right hu] at he
  omega

theorem move_cols : Fits a τ (fun b => ∑ r, move A j i u r b) := by
  intro b
  dsimp only
  have he := sum_congr (s₁ := univ) rfl fun r _ => p.balance r b
  rw [sum_add_distrib,sum_add_distrib,cols_tick,cols_tick] at he
  rw [Nat.add_right_cancel he]
  exact A.2.col b

/-- One unit is moved and the two adjacent row labels are exchanged. -/
def flip : Board a τ :=
  ⟨A.1 * swap i u,move A j i u,p.move_rows,p.move_cols⟩

theorem sign_flip : sign p.flip.1 = -sign A.1 := Alternant.sign_flip _ p.ne

end Pick
end Alternant

end Cumulants

end
end CommutingLifts
