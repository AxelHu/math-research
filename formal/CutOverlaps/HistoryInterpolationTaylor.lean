import CutOverlaps.HistoryInterpolationPolynomial

/-! The Taylor polynomial on the shrinking interval in the
original input coordinate. Its coefficients need no rescaling. -/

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

def series (f : ℝ → ℝ) (a : ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ j : Fin (k+1), Polynomial.C (iteratedDeriv j f a / j.val.factorial) *
    (Polynomial.X - Polynomial.C a)^j.val

theorem eval_series (f : ℝ → ℝ) (a x : ℝ) (k : ℕ) :
    (series f a k).eval x = Jet.taylor f a k x := by
  simp only [series,Jet.taylor,eval_finset_sum,eval_mul,eval_pow,eval_sub,eval_X,eval_C]

theorem degree_series (f : ℝ → ℝ) (a : ℝ) (k : ℕ) :
    (series f a k).natDegree < k+1 := by
  refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ ?_)
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow,natDegree_X_sub_C,Nat.mul_one]
  exact Nat.le_of_lt_succ i.isLt

theorem Nodes.taylor (q : Nodes z f K) (h : ℝ → ℝ) (a : ℝ)
    (dp : d = n+1) (pr : 0 ≤ r)
    (hit : ∀ i, |Jet.taylor h a n (f (z i))| ≤ r) :
    ChartBound (fun t => Jet.taylor h a n (f t)) (d*(2*r*(2*K)^d)) := by
  have bound := q.control (series h a n) ((degree_series _ _ _).trans_eq dp.symm)
    pr (fun i => (congrArg abs (eval_series _ _ _ _)).trans_le (hit i))
  simpa only [eval_series] using bound

end CutOverlaps.History.Cylinder
