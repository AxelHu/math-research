import DelayedFibres.Conditioned
import Mathlib.Tactic.Abel

/-! The second conditioning variable is chosen to preserve the original sum. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω)
variable (k : Ω → K) {G : Type*} [AddCommGroup G]
variable (x y z : Ω → G)

def splitKey (w : Ω) := (x w + z w) + (y w + z w)

/-- The two partial sums have uncertainty left even after their total has been given. -/
theorem split_cost :
    CE μ k (splitKey x y z) + CE μ (finer k (finer (x + y) z)) x ≤
       CE μ k (x + z) + CE μ k (y + z) := by
  let a := splitKey x y z
  let b := finer (x + y) z
  let p := finer (x + z) (y + z)
  have h₁ : CE μ (finer k b) x ≤ CE μ (finer k b) p := by
    apply CE_mono
    intro u v hu hv
    have hz : z u = z v := (Prod.mk.inj (Prod.mk.inj hu).2).2
    have he : x u + z u = x v + z v := (Prod.mk.inj hv).1
    rw [hz] at he
    exact add_right_cancel he
  have h₂ : CE μ (finer k b) p ≤ CE μ (finer k a) p := by
    apply CE_coarse
    intro u v hu
    refine Prod.ext (Prod.mk.inj hu).1 ?_
    have he : x u + y u = x v + y v := (Prod.mk.inj (Prod.mk.inj hu).2).1
    have hz : z u = z v := (Prod.mk.inj (Prod.mk.inj hu).2).2
    dsimp only [finer, a, splitKey]
    calc
      _ = x u + y u + (z u + z u) := by abel
      _ = _ := by rw [he, hz]; abel
  have h₃ : CE μ k (finer a p) ≤ CE μ k p := by
    apply CE_mono
    intro u v _ hu
    refine Prod.ext ?_ hu
    exact congrArg₂ (· + ·) (Prod.mk.inj hu).1 (Prod.mk.inj hu).2
  rw [CE_chain] at h₃
  exact (add_le_add le_rfl (h₁.trans h₂)).trans
    (h₃.trans (CE_pair_le _ _ _ _))

omit [Fintype Ω] in
theorem recover_pair (u v : Ω)
    (hs : splitKey x y z u = splitKey x y z v)
    (ht : (x + y + z) u = (x + y + z) v) :
    finer (x + y) z u = finer (x + y) z v := by
  have eq (w : Ω) : splitKey x y z w = (x + y + z) w + z w := by
    simp only [splitKey, Pi.add_apply]
    abel
  rw [eq, eq, ht] at hs
  have hz := add_left_cancel hs
  change (x + y) u + z u = (x + y) v + z v at ht
  rw [hz] at ht
  exact Prod.ext (add_right_cancel ht) hz

/-- The original sum and the key together recover the first two variables' sum
and the entire third variable. The loss bound uses no independence hypothesis. -/
theorem split_loss :
    CE μ k (x + y + z) - CE μ (finer k (splitKey x y z)) (x + y + z) ≤
    CE μ k (x + y + z) + CE μ k (x + z) + CE μ k (y + z)
      - CE μ k (finer (finer (x + y) z) x) := by
  have hm : CE μ k (finer (x + y) z) ≤
      CE μ k (finer (splitKey x y z) (x + y + z)) := by
    apply CE_mono
    intro u v _ he
    exact recover_pair _ _ _ u v (Prod.mk.inj he).1 (Prod.mk.inj he).2
  rw [CE_chain μ k (splitKey x y z)] at hm
  rw [CE_chain μ k (finer (x + y) z)]
  linarith only [hm, split_cost μ k x y z]

end DelayedFibres
