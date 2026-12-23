import CutOverlaps.HistoryCylinderPieces

/-! An elementary product rule for bounds and Lipschitz estimates.
It will be used on the actual, possibly extremely close, Lagrange nodes. -/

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

structure ChartBound (f : ℝ → ℝ) (K : ℝ) : Prop where
  value : ∀ x ∈ seg, |f x| ≤ K
  change : ∀ x ∈ seg, ∀ y ∈ seg, |f x-f y| ≤ K*|x-y|

theorem ChartBound.nn (hf : ChartBound f K) : 0 ≤ K :=
  (abs_nonneg _).trans (hf.value 0 zero)

theorem ChartBound.mul (hf : ChartBound f K) (hg : ChartBound g M) :
    ChartBound (fun t => f t*g t) (2*K*M) := by
  have k := hf.nn
  have q := hg.nn
  refine ⟨?_,?_⟩
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul ((hf.value _ hx).trans (by linarith)) (hg.value _ hx)
      (abs_nonneg _) (by positivity)
  intro x hx y hy
  have tri := abs_sub_le (f x*g x) (f x*g y) (f y*g y)
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul] at tri
  refine tri.trans ((add_le_add
    (mul_le_mul (hf.value _ hx) (hg.change _ hx _ hy) (abs_nonneg _) k)
    (mul_le_mul (hf.change _ hx _ hy) (hg.value _ hy) (abs_nonneg _)
      (by positivity))).trans_eq ?_)
  ring

theorem ChartBound.mono (hf : ChartBound f K) (le : K ≤ M) : ChartBound f M :=
  ⟨fun x hx => (hf.value x hx).trans le,fun x hx y hy =>
    (hf.change x hx y hy).trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))⟩

theorem prod_bound {I : Type*} (s : Finset I) (A : I → ℝ → ℝ)
    (all : ∀ i ∈ s, ChartBound (A i) K) :
    ChartBound (fun t => ∏ i ∈ s, A i t) ((2*K)^s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero]
    exact ⟨fun _ _ => abs_one.le,fun _ _ _ _ => by rw [sub_self,abs_zero,one_mul]; positivity⟩
  | @insert i s hi ih =>
    have left := all i (Finset.mem_insert_self _ _)
    have right := ih fun j hj => all j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact left.mul right

end CutOverlaps.History.Cylinder
