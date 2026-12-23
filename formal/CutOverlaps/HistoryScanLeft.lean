import CutOverlaps.HistoryScanCharge

/-! Exposing earlier true records gives a lower bound in terms
of the one-letter uncertainty on the translated complex grid. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

theorem letter_floor (L : q.R → X) (n v : ℕ) :
    FromLeft q p L v - 6 ≤ entropy q.paths univ (Grid.moved (symbol L) n)
      ((q.location p v).pair (listing q L n)) := by
  let U := Grid.moved (symbol L) n
  let Y := q.location p v
  let T := (CutOverlaps.words q.R n).pair (Grid.moved Y n)
  have high := Shared.signal q.paths U T Y
  have pre : (T.pair Y).refines (Y.pair (listing q L n)) :=
    (snd _ _).pair (((fst _ _).trans (fst _ _)).trans (Clock.listing_known (records q) L n))
  have low := entropy_mono q.paths MeasurableSet.univ U pre
  have eq : entropy q.paths univ U T = FromLeft q p L v :=
    Clock.fresh_price (records q) (Clock.symbol_ahead (records q) L) (q.ahead p v) n
  have cost : entropy q.paths univ Y T ≤ 6 := predict q p n v
  change _ ≤ entropy q.paths univ U (Y.pair _)
  linarith only [high,low,eq,cost]

theorem left_cost (L : q.R → X) (v l : ℕ) :
    l * (FromLeft q p L v - 6) ≤
      entropy q.paths univ (listing q L l) (q.location p v) := by
  induction l with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact entropy_nonneg q.paths MeasurableSet.univ _ _
  | succ l ih =>
    have h : listing q L (l+1) = (listing q L l).pair (Grid.moved (symbol L) l) :=
      Clock.listing_add (records q) L l
    rw [Nat.cast_succ,add_mul,one_mul,h]
    exact (add_le_add ih (letter_floor q p L l v)).trans_eq
      (Shared.chain q.paths (listing q L l) (Grid.moved (symbol L) l) (q.location p v)).symm

theorem left_balance (L : q.R → X) (l v : ℕ) :
    entropy q.paths univ (listing q L l) (q.location p v) =
      l * Dictionary.price q.ν L + entropy q.paths univ (q.location p v) (listing q L l) -
        pointPrice q p v := by
  have h := balance q.paths univ (listing q L l) (blank _) (q.location p v)
  have charge : entropy q.paths univ (listing q L l) (blank _) = l * Dictionary.price q.ν L :=
    Clock.listing_price (records q) L l
  rw [pair_unit,pair_unit,charge] at h
  unfold pointPrice
  linarith only [h]

theorem cheaper (L : q.R → X) {v w : ℕ} (h : v ≤ w) :
    FromLeft q p L w ≤ FromLeft q p L v :=
  entropy_mono _ MeasurableSet.univ _ (q.nested p h)

end CutOverlaps.History.Sets.Scan
