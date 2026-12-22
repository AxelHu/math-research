import EntropySecondOrder.LatticeEntropy

/-!
# An independent finite perturbation of a lattice Gaussian

Entropy here is the entropy of the output, computed with its full
fibres, even when the finite perturbation has collisions.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

structure Noise (α : Type*) [Fintype α] where
  p : α → ℝ
  pos : ∀ a, 0 < p a
  total : ∑ a, p a = 1

namespace Noise
variable {α : Type*} [Fintype α] (P : Noise α) {s : ℝ}

def joint (s : ℝ) (z : α × ℤ) := P.p z.1 * lattice s z.2
def shifted (F : α → ℤ) (z : α × ℤ) := z.2 + F z.1
def mass (s : ℝ) (F : α → ℤ) (x : ℤ) := ∑ a, P.p a * lattice s (x-F a)
def ent (s : ℝ) (F : α → ℤ) := countableEntropy (P.joint s) (shifted F)
def info (s : ℝ) (F : α → ℤ) (z : α × ℤ) :=
  P.joint s z * (-log (P.mass s F (shifted F z)))

theorem joint_pos (hs : 0 < s) (z : α × ℤ) : 0 < P.joint s z :=
  mul_pos (P.pos _) (lattice_pos hs _)

theorem joint_total (hs : 0 < s) : HasSum (P.joint s) 1 := by
  have h : Summable (P.joint s) :=
    summable_mul_of_summable_norm (hasSum_fintype P.p).summable.norm (lattice_total hs).summable.norm
  have he : (∑' z, P.joint s z) = 1 := by
    rw [h.tsum_prod,tsum_fintype]
    simp only [joint,tsum_mul_left,(lattice_total hs).tsum_eq,mul_one,P.total]
  exact he ▸ h.hasSum

theorem joint_finite (hs : 0 < s) :
    Summable (fun z => P.joint s z * (-log (P.joint s z))) := by
  have ha := summable_mul_of_summable_norm
    (hasSum_fintype (fun a => P.p a * (-log (P.p a)))).summable.norm (lattice_total hs).summable.norm
  have hb := summable_mul_of_summable_norm (hasSum_fintype P.p).summable.norm (lattice_finite hs).norm
  refine (ha.add hb).congr fun z => ?_
  rw [joint,log_mul (P.pos _).ne' (lattice_pos hs _).ne']
  ring

theorem mass_pos (hs : 0 < s) (F : α → ℤ) (x : ℤ) : 0 < P.mass s F x := by
  have he : (univ : Finset α).Nonempty := by
    by_contra! h
    have ht := P.total
    rw [h,sum_empty] at ht
    exact zero_ne_one ht
  exact sum_pos (fun a _ => mul_pos (P.pos a) (lattice_pos hs _)) he

theorem atom (hs : 0 < s) (F : α → ℤ) (z : α × ℤ) :
    countableAtom (P.joint s) (shifted F) z = P.mass s F (shifted F z) := by
  classical
  have h := countableAtom_summable _ (shifted F) (P.joint_pos hs) (P.joint_total hs) z
  rw [countableAtom, h.tsum_prod, tsum_fintype]
  refine sum_congr rfl fun a _ => ?_
  rw [tsum_eq_single (shifted F z - F a)]
  · rw [if_pos (show shifted F (a, shifted F z - F a) = shifted F z from sub_add_cancel _ _)]
    rfl
  intro k hk
  exact if_neg (fun h => hk (eq_sub_iff_add_eq.mpr h))

theorem info_sum (hs : 0 < s) (F : α → ℤ) : HasSum (P.info s F) (P.ent s F) := by
  have h := countableEntropy_summable _ (shifted F) (P.joint_pos hs)
    (P.joint_total hs) (P.joint_finite hs)
  unfold info ent countableEntropy
  simp_rw [← P.atom hs]
  exact h.hasSum

end Noise
end EntropySecondOrder.Example
