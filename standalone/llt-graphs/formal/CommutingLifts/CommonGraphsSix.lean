module
public import CommutingLifts.CommonGraphsPrepend

/-!
# Two coefficient tests for the six coincident boxes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Six

/-- The partition 01 | 23 | 45. -/
def matching : Labels 6 := fun i => i.val / 2

def atom (c : Labels 6) (d : ℕ) (w : Binary 6) : ℤ :=
  if inv (complete 6) c w = d then
    (if ones w = 3 then 1 else 0) - (if ones w = 2 then 1 else 0)
  else 0

theorem coefficient (c : Labels 6) (d : ℕ) :
    (profile (complete 6) 3 c).coeff d = ∑ w, atom c d w := by
  rw [profile,ite_eq_right (by decide : 3 ≠ (0:ℕ)),coeff_sub,slice,slice,
    finsetSum_coeff,finsetSum_coeff,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [atom,show 3-1 = (2:ℕ) by decide]
  by_cases h : inv (complete 6) c w = d
  · simp [h,apply_ite (fun p : ℤ[X] => p.coeff d),coeff_X_pow]
  simp [h,Ne.symm h,apply_ite (fun p : ℤ[X] => p.coeff d),coeff_X_pow]

def vector (a b c d e f : Fin 2) : Binary 6 :=
  addTwo a b (addTwo c d (addTwo e f Fin.elim0))

/-- Use the six binary letters, so neither a list of permutations nor a
choice of standard tableaux enters the coefficient calculation. -/
theorem binary (f : Binary 6 → ℤ) :
    ∑ w, f w = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      ∑ e : Fin 2, ∑ g : Fin 2, f (vector a b c d e g) := by
  rw [two_sums]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [two_sums]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [two_sums]
  refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg (fun w : Binary 0 => f (addTwo a b (addTwo c d (addTwo e g w))))
    (Subsingleton.elim _ _)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem six_edges : (profile (complete 6) 3 (one 6)).coeff 6 = 1 := by
  rw [coefficient,binary]
  simp only [Fin.sum_univ_two]
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem missing : (profile (complete 6) 3 matching).coeff 2 = 0 := by
  rw [coefficient,binary]
  simp only [Fin.sum_univ_two]
  decide +kernel

end Six

end CommonGraphs

end
end CommutingLifts
