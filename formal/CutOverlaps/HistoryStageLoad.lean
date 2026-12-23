import CutOverlaps.HistoryStagePrice

/-! Alphabet-size entropy bounds independent of the target law. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}
open Dictionary

def count (X : Type*) [Fintype X] := Real.log (Fintype.card X) / Real.log 2

def letterCost (G : Generators σ) := Real.log G.family.system.letters.card / Real.log 2

theorem count_prod (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    count (X × Y) = count X + count Y := by
  unfold count
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem count_word (X : Type*) [Fintype X] (n : ℕ) :
    count (Word X n) = count X * n := by
  unfold count
  rw [show Fintype.card (Word X n) = (Fintype.card X)^n by simp [Word],
    Nat.cast_pow,Real.log_pow]
  ring

theorem count_target (G : Generators σ) (n : ℕ) :
    count (Scale.Support G.family.system n) ≤ letterCost G * n := by
  letI := Scale.support_nonempty G.family.system n
  have le := Real.log_le_log (by positivity) (Scale.support_card G.family.system n)
  rw [Real.log_pow] at le
  refine (div_le_div_of_nonneg_right le Pressure.log_two_pos.le).trans_eq ?_
  unfold letterCost
  ring

theorem price_target (q : Source K) {n : ℕ}
    (x : q.A → Scale.Support G.family.system n) :
    Dictionary.price q.ν x ≤ letterCost G * n := by
  letI := Scale.support_nonempty G.family.system n
  exact (Route.choices q.ν x).trans (count_target G n)

theorem price_word (q o : Source K) (x : q.A → Word o.A m) :
    Dictionary.price q.ν x ≤ count o.A * m :=
  (Route.choices q.ν x).trans_eq (count_word o.A m)

theorem count_positive (X : Type*) [Fintype X] [Nonempty X] : 0 ≤ count X :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := X)))) Pressure.log_two_pos.le

end CutOverlaps.History.Cylinder
