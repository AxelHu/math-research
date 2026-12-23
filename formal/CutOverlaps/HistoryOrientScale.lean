import CutOverlaps.HistoryOrientConcat
import CutOverlaps.PlaceSelectSplitWide

/-! Estimates for a fixed outer word. The two inputs arriving
from the stopped word are compared with its stationary continuation. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

open DistinctPressure.PacketGain

theorem quarter (u : ℕ) : 4*period (u+2) = period u := by
  rw [DistinctPressure.PacketGain.Clock.split_period]
  have two : period 2 = 1/4 := by rw [period,tolerance_nat];norm_num
  rw [two]
  ring

theorem four_points {A' : Type*} [PseudoMetricSpace A'] {x y e f : A'}
    {t : ℝ} (a : dist x e ≤ t) (b : dist y f ≤ t) (c : dist e f ≤ 2*t) :
    dist x y ≤ 4*t := by
  linarith only [a,b,c,dist_triangle x e y,dist_triangle e f y,dist_comm y f]

theorem close_forward (d : Disks.Ground F K D I V i r)
    (P : List A) (hz : z ∈ K) (hw : w ∈ K) (small : dist z w ≤ period u) :
    dist (W P z) (W P w) ≤ Split.band d * period (⌈Split.loss φ I P⌉₊+u) := by
  have t := (d.lipschitz P (on_set d hw) (on_set d hz)).1
  have upper := (Split.slope d P (interior_subset (d.base.sub hw))).2
  have ce := Nat.ceil_lt_add_one (Split.loss_nn d P)
  have scale : tolerance (Split.loss φ I P) ≤ 2*period ⌈Split.loss φ I P⌉₊ := by
    rw [period,show (2:ℝ) = (2:ℝ)^(1:ℕ) by norm_num,tolerance_cost]
    exact tolerance_anti (by push_cast;linarith only [ce])
  refine t.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (upper.trans scale)
    (zero_le_one.trans d.data.large)) small dist_nonneg
    (mul_nonneg (zero_le_one.trans d.data.large) (mul_nonneg (by norm_num) (period_pos _).le))).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Split.wide d).1 (period_pos _).le)
  rw [DistinctPressure.PacketGain.Clock.split_period]
  exact le_of_eq (by ring)

def margin (d : Disks.Ground F K D I V i r) := ⌈Split.tax d⌉₊+1

theorem close_backward (d : Disks.Ground F K D I V i r)
    (P : List A) (hz : z ∈ K) (hw : w ∈ K)
    (small : dist (W P z) (W P w) ≤ 2*period (⌈Split.loss φ I P⌉₊+u+margin d)) :
    dist z w ≤ period u := by
  have r := Split.expand d P (interior_subset (d.base.sub hz))
    (interior_subset (d.base.sub hw))
  apply le_of_mul_le_mul_left _ (tolerance_pos (Split.fee d P))
  refine r.trans (small.trans ?_)
  rw [period,period,← Grid.tolerance_add,show (2:ℝ) = (2:ℝ)^(1:ℕ) by norm_num,tolerance_cost]
  apply tolerance_anti
  unfold margin Split.fee
  push_cast
  linarith only [Nat.le_ceil (Split.loss φ I P),Nat.le_ceil (Split.tax d)]

end CutOverlaps.History.Oriented
