import CutOverlaps.QuotientTransverse

/-! Pay at most k bits, up to a bounded error, for each extra
bounded coordinate on a fixed event. The base partition is arbitrary. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

open Past.Quotient Packet Module

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def stripe (R : Raster Ω I) (i : I) : Raster Ω Unit where
  value x _ := R.value x i
  meas _ := R.meas i
  bound := by
    obtain ⟨D,h⟩ := R.bound
    exact ⟨D,fun x _ => h x i⟩

theorem fibre_cost (μ : Measure Ω) [IsProbabilityMeasure μ] {G : Set Ω} (mg : MeasurableSet G)
    (J : Cells Ω) (R : Raster Ω I) (bounded : ∀ x i, |R.value x i| ≤ 1)
    (k : ℕ) (S : Finset I) :
    Past.Quotient.cost μ G (J.pair (R.cells k 1 S)) ≤ Past.Quotient.cost μ G J +
      S.card * (μ.real G * k + 3 / Real.log 2) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero,zero_mul,add_zero]
    apply cost_mono μ mg
    intro x y h
    exact ⟨h,R.same.mpr (by simp)⟩
  | @insert i S hi ih =>
    let X := J.pair (R.cells k 1 S)
    let Y := (stripe R i).cells k 1 Finset.univ
    have ref : (X.pair Y).refines (J.pair (R.cells k 1 (insert i S))) := by
      intro x y h
      refine ⟨h.1.1,R.same.mpr ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact (stripe R j).same.mp h.2 () (Finset.mem_univ _)
      exact R.same.mp h.1.2 _ mem
    have single := scalar_cost μ mg (stripe R i) k one_pos (fun x => bounded x i)
    refine (cost_mono μ mg ref).trans ((cost_joint μ mg X Y).trans ?_)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
    exact add_le_add ih single

end CutOverlaps.Dictionary.MetricCode
