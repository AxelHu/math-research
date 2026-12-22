import EntropySecondOrder.ChangeLaw
import EntropySecondOrder.GaussianMass

/-!
# Entropy loss on deleting a centered independent coordinate

Only the finite perturbation needs a second moment. The reference
Gaussian is not truncated. The signed mixed term cancels on each slice
before the infinite sum is taken.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Noise
variable {α : Type*} [Fintype α] (P : Noise α) {s : ℝ}

def drift (s : ℝ) (V : α → ℤ) (z : α × ℤ) :=
  P.joint s z * (beta s * (2*(z.2:ℝ)*V z.1 + (V z.1:ℝ)^2))

theorem change_bound (hs : 0 < s) (F V : α → ℤ) (z : α × ℤ) :
    P.info s (F+V) z ≤ P.info s F z + P.drift s V z +
      P.shiftedLaw s F V z - P.joint s z := by
  have hp := P.joint_pos hs z
  have hq := P.shiftedLaw_pos hs F V z
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [mul_sub, mul_div_cancel₀ _ hp.ne',mul_one,log_div hq.ne' hp.ne'] at h
  have he :
      log (P.shiftedLaw s F V z) - log (P.joint s z) =
        log (P.mass s F (shifted F z)) - log (P.mass s (F+V) (shifted (F+V) z)) -
          beta s * (2*(z.2:ℝ)*V z.1+(V z.1:ℝ)^2) := by
    have ht := mul_pos (P.pos z.1) (lattice_pos hs (z.2+V z.1))
    have hl := P.mass_pos hs F (shifted F z)
    have hr := P.mass_pos hs (F+V) (shifted (F+V) z)
    rw [shiftedLaw,joint,log_div (mul_pos ht hl).ne' hr.ne',log_mul ht.ne' hl.ne',
      log_mul (P.pos _).ne' (lattice_pos hs _).ne',
      log_mul (P.pos _).ne' (lattice_pos hs _).ne']
    have h₁ := log_lattice hs (z.2 + V z.1)
    rw [Int.cast_add] at h₁
    linarith only [h₁, log_lattice hs z.2]
  rw [he] at h
  unfold info drift
  linarith only [h]

theorem drift_sum {V : α → ℤ} {q : ℝ}
    (h₁ : (∑ a, P.p a * (V a:ℝ)) = 0)
    (h₂ : (∑ a, P.p a * (V a:ℝ)^2) = q) (s : ℝ) (k : ℤ) :
    ∑ a, P.drift s V (a,k) = lattice s k * (beta s*q) := by
  calc
    _ = lattice s k * (beta s * (2*(k:ℝ)*(∑ a, P.p a * (V a:ℝ)) +
        ∑ a, P.p a * (V a:ℝ)^2)) := by
      simp only [mul_sum,mul_add,← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      unfold drift joint
      ring
    _ = _ := by rw [h₁,h₂,mul_zero,zero_add]

variable {P}
theorem Separate.entropy_loss {F V : α → ℤ} {q : ℝ} (h : P.Separate F V)
    (hs : 0 < s) (h₁ : (∑ a, P.p a * (V a:ℝ)) = 0)
    (h₂ : (∑ a, P.p a * (V a:ℝ)^2) = q) :
    P.ent s (F+V) ≤ P.ent s F + beta s * q := by
  have hd := (lattice_total hs).mul_right (beta s*q)
  rw [one_mul] at hd
  have hu := (Equiv.prodComm ℤ α).hasSum_iff.mpr (h.total hs)
  have hv : HasSum (fun k : ℤ => ∑ a, P.shiftedLaw s F V (a,k)) 1 :=
    hu.prod_fiberwise (fun _ => hasSum_fintype _)
  have hm := (((P.sum_info hs F).add hd).add hv).sub (lattice_total hs)
  rw [add_sub_cancel_right] at hm
  refine hasSum_le ?_ (P.sum_info hs (F+V)) hm
  intro k
  have hp : ∑ a, P.joint s (a,k) = lattice s k := by
    simp only [joint,← sum_mul,P.total,one_mul]
  have he := sum_le_sum (s := univ) (fun a _ => P.change_bound hs F V (a,k))
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,P.drift_sum h₁ h₂,hp] at he
  exact he

end Noise
end EntropySecondOrder.Example
