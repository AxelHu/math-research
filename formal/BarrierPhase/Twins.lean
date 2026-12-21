import BarrierPhase.LinearBarrier

/-!
# A concrete correlated law

With probability 1/8 both children move by -log 2. With probability
1/2 both move by log 2. The remaining probability 3/8 gives no children.
The tilted single-step law is the symmetric walk on ±log 2.
-/

namespace BarrierPhase.Twins

open Real

noncomputable section

def law : Prob (Fin 3) where
  p u := if u.val = 0 then 1/8 else if u.val = 1 then 1/2 else 3/8
  nonneg := by intro u; split_ifs <;> norm_num
  mass := by norm_num [Fin.sum_univ_succ]

def active (u : Fin 3) (_ : Fin 2) : ℝ := if u.val = 2 then 0 else 1

def shift (u : Fin 3) (_ : Fin 2) := if u.val = 0 then -log 2 else log 2

private theorem second :
    ∑ j : Fin 3 × Fin 2, law.p j.1*active j.1 j.2*exp (-(shift j.1 j.2))*
      shift j.1 j.2^2 = (log 2)^2 := by
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ,law,active,shift,exp_neg,exp_log]
  ring

def family : Family (Fin 3) (Fin 2) where
  P := law
  a := active
  indicator := by intro u i; unfold active; split <;> simp
  d := shift
  normal := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ,law,active,shift,exp_neg,exp_log]
  center := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ,law,active,shift,exp_neg,exp_log]
  variance := by
    rw [second]
    exact pow_pos (Real.log_pos (by norm_num)) _

theorem constant : family.step.C = π^2/2*(log 2)^2 := by
  rw [← second]
  rfl

theorem actual :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      0 < (law.tree (Fin 2)).real (family.alive δ) ∧
      |log ((law.tree (Fin 2)).real (family.alive δ)) +
        √((π^2/2*(log 2)^2)/δ)| ≤ A := by
  rw [← constant]
  exact family.linear_log_error

end

end BarrierPhase.Twins
