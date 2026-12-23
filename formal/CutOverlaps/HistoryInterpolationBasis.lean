import CutOverlaps.HistoryInterpolationNodes
import Mathlib.LinearAlgebra.Lagrange

/-! Bounded Lagrange basis functions and their Lipschitz constants
after pullback along the common suffix. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet Scaled
open Phase (period period_pos)
open DistinctPressure Pressure Pressure.Interval PacketGain
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {d n m : ℕ} {x y r K M H : ℝ} {f g h : ℝ → ℝ}
variable {z : Fin d → ℝ} {i j : Fin d}
open Polynomial

theorem Nodes.factor (q : Nodes z f K) (ne : i ≠ j) :
    ChartBound (fun x => (Lagrange.basisDivisor (f (z i)) (f (z j))).eval (f x)) K := by
  have pos : 0 < |f (z i) - f (z j)| := abs_pos.mpr (sub_ne_zero.mpr (q.inj.ne ne))
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X]
  constructor
  · intro x hx
    rw [abs_mul,abs_inv,inv_mul_le_iff₀ pos]
    have unit : |x-z j| ≤ 1 := abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (q.loc j).1).trans hx.2,(sub_le_self _ hx.1).trans (q.loc j).2⟩
    refine (q.ratio i j ne _ hx _ (q.loc j)).trans ?_
    rw [mul_comm _ K]
    exact mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans q.large) pos.le) unit
  intro x hx y hy
  rw [←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_inv,inv_mul_le_iff₀ pos]
  exact (q.ratio i j ne _ hx _ hy).trans_eq (by ring)

theorem Nodes.basis (q : Nodes z f K) (i : Fin d) :
    ChartBound (fun x =>
      (Lagrange.basis Finset.univ (f ∘ z) i).eval (f x)) ((2*K)^d) := by
  let s := Finset.univ.erase i
  simp only [Lagrange.basis,eval_prod,Function.comp_apply]
  refine (prod_bound s
    (fun j x => (Lagrange.basisDivisor (f (z i)) (f (z j))).eval (f x))
    (fun j hj => q.factor (Finset.mem_erase.mp hj).1.symm)).mono ?_
  apply pow_le_pow_right₀ (by linarith only [q.large])
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)

end CutOverlaps.History.Cylinder
