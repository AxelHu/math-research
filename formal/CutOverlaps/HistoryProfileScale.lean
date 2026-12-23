import CutOverlaps.HistoryProfileCouple

/-! A common exterior prefix translates the dyadic scale up to
the ceiling of the original distortion toll. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

theorem scale_upper (P : Piece G) (f : X → unitInterval)
    (room : (v:ℝ) ≤ P.cost + u) :
    level (observed μ (P.act ∘ f)) v ≤ level (observed μ f) u + three := by
  rw [Tail.level,Tail.level,←pull (projected μ f)]
  refine charge_level (projected _ _) ?_
  intro x y same
  refine (forward P _ _).trans ((mul_le_mul_of_nonneg_left
    (bin_dist same) (Components.tolerance_pos _).le).trans ?_)
  simp only [period,← Grid.tolerance_add]
  exact Components.tolerance_anti room

theorem scale_lower (D : Distortion.Data G.map Line.segment) (P : Piece G)
    (f : X → unitInterval) (room : Tail.charge D P + u ≤ (v:ℝ)) :
    level (observed μ f) u ≤ level (observed μ (P.act ∘ f)) v + three := by
  rw [Tail.level,Tail.level,←pull (projected μ (P.act ∘ f))]
  refine charge_level (projected _ _) ?_
  intro x y same
  apply le_of_mul_le_mul_left _ (Components.tolerance_pos (Tail.charge D P))
  refine (inverse D P _ _).trans ((bin_dist same).trans ?_)
  simp only [period,← Grid.tolerance_add]
  exact Components.tolerance_anti room

variable (p : Sep D a) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

def error (p : Sep D a) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval) :=
  p.rate hol * (⌈p.extra+toll D⌉₊+1:ℝ) + 2*three

theorem approximation (pos : 0 ≤ a)
    (ν : Measure Y) [IsProbabilityMeasure ν] (z : Y → unitInterval) (le : v ≤ k*n) :
    |level (observed ((p.restart n k).ν.prod ν)
      (run (p.restart n k).piece z)) v - p.rate hol * v| ≤ error p hol := by
  have deep x : ((k*n:ℕ):ℝ) ≤ ((p.restart n k).piece x).cost := by
    rw [Nat.cast_mul]
    exact (p.restart_cost n k x).1
  have h := long_compare _ _ (p.restart_fixed hol n k) deep ν z le
  rw [error]
  refine (abs_sub_le _ (level (p.law hol) v) _).trans
    ((add_le_add h (p.level_rate hol pos v)).trans_eq ?_)
  ring

end CutOverlaps.History.Profile
