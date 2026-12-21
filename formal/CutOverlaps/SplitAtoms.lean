import CutOverlaps.SplitWeights

/-! A single conditional atom, multiplied by its fiber
mass, is at most the corresponding unconditioned atom. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Split

variable {E D : Type*} (p : Law E) (σ : Fin p.size → D)

theorem atom (t : Tags σ) (j : Fin (group σ t).card) :
    mass p σ t * (child p σ t).fiber j ≤ p.fiber (atIndex σ t j) := by
  let z := p.value (atIndex σ t j)
  let f (i) := if p.value i = z then p.weight i else 0
  rw [Law.fiber_sum,Law.fiber_sum,mul_sum]
  refine le_trans (b := ∑ i ∈ group σ t, f i) ?_ ?_
  · rw [←at_sum]
    refine sum_le_sum fun k _ => ?_
    change mass p σ t * (if p.value (atIndex σ t k) = z then
      (child p σ t).weight k else 0) ≤ f (atIndex σ t k)
    dsimp only [f]
    rw [mul_ite,share,mul_zero]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by
    unfold f
    split <;> [exact (p.positive i).le;exact le_rfl])

theorem atom_price (t : Tags σ) (j : Fin (group σ t).card) :
    bits (p.fiber (atIndex σ t j)) ≤ bits (mass p σ t) + bits ((child p σ t).fiber j) := by
  have a := pos p σ t
  have b := (child p σ t).fiber_positive j
  have le := Real.log_le_log (mul_pos a b) (atom p σ t j)
  rw [Real.log_mul a.ne' b.ne'] at le
  rw [bits,bits,bits,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [le]) log_two_pos.le

theorem conditional_price (t : Tags σ) :
    ∑ j, (child p σ t).weight j * bits (p.fiber (atIndex σ t j)) ≤
      bits (mass p σ t) + (child p σ t).information := by
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (atom_price p σ t j)
    ((child p σ t).positive j).le).trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib,←sum_mul]
  exact congrArg₂ (· + ·)
    ((congrArg (· * bits (mass p σ t)) (child p σ t).one).trans (one_mul _))
    (child p σ t).formula.symm

end CutOverlaps.Dictionary.Split
