import EntropySecondOrder.Noise

/-!
# Entropy before adding perturbations and a uniform lower bound
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Noise
variable {α : Type*} [Fintype α] (P : Noise α) {s : ℝ}

theorem sum_info (hs : 0 < s) (F : α → ℤ) :
    HasSum (fun k : ℤ => ∑ a, P.info s F (a,k)) (P.ent s F) := by
  have h := (Equiv.prodComm ℤ α).hasSum_iff.mpr (P.info_sum hs F)
  exact h.prod_fiberwise (fun k => hasSum_fintype _)

theorem zero_ent (hs : 0 < s) : P.ent s 0 = baseEntropy s := by
  have h : (fun k : ℤ => ∑ a, P.info s 0 (a,k)) =
      (fun k => lattice s k * (-log (lattice s k))) := by
    funext k
    simp only [info,shifted,joint,Pi.zero_apply,add_zero,mass,sub_zero,
      ← sum_mul,P.total,one_mul]
  have hb := P.sum_info hs 0
  rw [h] at hb
  exact hb.tsum_eq.symm

theorem mass_le (hs : 0 < s) (F : α → ℤ) (x : ℤ) :
    P.mass s F x ≤ 1 / partition s := by
  calc
    _ ≤ ∑ a, P.p a * (1 / partition s) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (P.pos a).le
      exact div_le_div_of_nonneg_right
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (beta_pos hs).le) (sq_nonneg _))) (partition_pos hs).le
    _ = _ := by rw [← sum_mul,P.total, one_mul]

theorem ent_lower (hs : 0 < s) (F : α → ℤ) :
    log (partition s) ≤ P.ent s F := by
  have hb := (P.joint_total hs).mul_right (log (partition s))
  rw [one_mul] at hb
  refine hasSum_le ?_ hb (P.info_sum hs F)
  intro z
  apply mul_le_mul_of_nonneg_left _ (P.joint_pos hs z).le
  have h := log_le_log (P.mass_pos hs F (shifted F z)) (P.mass_le hs F (shifted F z))
  rw [one_div, log_inv] at h
  linarith only [h]

end Noise
end EntropySecondOrder.Example
