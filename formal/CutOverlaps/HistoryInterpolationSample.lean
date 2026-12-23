import CutOverlaps.HistoryInterpolationRemainder

/-! The interpolation polynomial is controlled by measured values
plus the residual error. Both estimates use the same real scale. -/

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

theorem ChartBound.congr (bound : ChartBound f K) (e : EqOn g f seg) :
    ChartBound g K := by
  refine ⟨?_,?_⟩
  · intro x hx
    rw [e hx]
    exact bound.value x hx
  intro x hx y hy
  rw [e hx,e hy]
  exact bound.change x hx y hy

def factor (d : ℕ) (K : ℝ) := 1 + d*(4*(2*K)^d)

theorem factor_big (d : ℕ) (large : 1 ≤ K) : 1 ≤ factor d K := by
  have k := zero_le_one.trans large
  exact le_add_of_nonneg_right (by positivity)

theorem sample (q : Nodes z g K) (d0 : d = n+2) (pr : 0 ≤ r)
    (hit : ∀ i, |f (g (z i))| ≤ r)
    (err : ChartBound (fun t => residue f (g 0) n (g t)) r) :
    ChartBound (f ∘ g) (factor d K*r) := by
  have known (i) : |Jet.taylor f (g 0) (n+1) (g (z i))| ≤ 2*r := by
    have e := err.value _ (q.loc i)
    unfold residue at e
    have tri := abs_sub_le (f (g (z i))) 0 (residue f (g 0) n (g (z i)))
    rw [sub_zero,zero_sub,abs_neg,show f (g (z i)) - residue f (g 0) n (g (z i)) =
      Jet.taylor f (g 0) (n+1) (g (z i)) from sub_sub_cancel _ _] at tri
    rw [two_mul]
    exact tri.trans (add_le_add (hit i) e)
  have poly := q.taylor f (g 0) d0 (show 0 ≤ 2*r by positivity) known
  refine ((err.add poly).mono (le_of_eq ?_)).congr ?_
  · unfold factor
    ring
  intro x _
  simp only [Function.comp_apply,residue,sub_add_cancel]

end CutOverlaps.History.Cylinder
