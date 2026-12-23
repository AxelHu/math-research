import CutOverlaps.HistoryInterpolationBasis

/-! One interpolation constant for every polynomial of degree
less than the prescribed number of nodes. -/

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

theorem ChartBound.add (first : ChartBound f K) (second : ChartBound g M) :
    ChartBound (fun t => f t+g t) (K+M) := by
  refine ⟨fun x hx => (abs_add_le _ _).trans (add_le_add (first.value x hx)
    (second.value x hx)),?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (first.change x hx y hy) (second.change x hx y hy))

theorem sum_bound (A : Fin d → ℝ → ℝ) (all : ∀ i, ChartBound (A i) K) :
    ChartBound (fun t => ∑ i, A i t) (d*K) := by
  have c : (∑ _ : Fin d, K) = d*K := by simp
  refine ⟨?_,?_⟩
  · intro x hx
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => (all i).value x hx).trans_eq c)
  intro x hx y hy
  rw [←Finset.sum_sub_distrib,←c,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => (all i).change x hx y hy)

theorem Nodes.control (q : Nodes z f K) (P : Polynomial ℝ) (low : P.natDegree < d)
    (pr : 0 ≤ r) (hit : ∀ i, |P.eval (f (z i))| ≤ r) :
    ChartBound (fun t => P.eval (f t)) (d*(2*r*(2*K)^d)) := by
  have deg : P.degree < (Finset.univ : Finset (Fin d)).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast low
  have rep := Lagrange.eq_interpolate (q.inj.injOn) deg
  rw [rep,Lagrange.interpolate_apply]
  simp only [eval_finset_sum,eval_mul,eval_C]
  apply sum_bound
  intro i
  have flat : ChartBound (fun _ => P.eval ((f ∘ z) i)) r :=
    ⟨fun _ _ => hit i,fun _ _ _ _ => by rw [sub_self,abs_zero]; positivity⟩
  exact flat.mul (q.basis i)

end CutOverlaps.History.Cylinder
