import CutOverlaps.SurveySeries

noncomputable section

/-! Resolution bounds in scalar form. The expensive
count, the excess of summing spelling entropies and
the ordered multiplier entropy may be controlled
in expectation over the starts. -/

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Series
open Transfer Lags

def widthFactor (K : Type*) [Fintype K] := (2:ℝ)^(Transfer.width K+1)

def packets (K : Type*) [Fintype K] (η : ℝ) (l : ℕ) (t m B Δ : ℝ) :=
  Board.factor K * (m * (widthFactor K * extent K) +
    32*(widthFactor K * (Frames.shifts K *
        ((Real.exp 1-1)*t*η + (Fintype.card K:ℝ)*(Real.log 2*Δ))) +
      (2:ℝ)⁻¹^l * (Frames.shifts K * (5*Fintype.card K*B))))

variable {A K Ω : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K] [Fintype Ω]
    {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t N m : ℕ} {q : Schedule Ω N (t*b) m}
    (a : Series p f c τ b t q)

theorem tail_formula (η : ℝ) (l : ℕ) :
    a.tailBound η l = packets K η l a.horizon m a.separate a.excess := by
  change Average.mean q (fun u => (a.trial u).tailBound η a.horizon l) = _
  simp only [Survey.tailBound,Frames.reserve,q.size,Frames.amount,Frames.excess]
  rw [Average.left,Average.add,Average.constant,Average.left,Average.add,
    Average.left,Average.left,Average.add,Average.constant,Average.left,Average.left,
    Average.left,Average.left,Average.left]
  rfl

def volume (t b m : ℕ) := (m:ℝ)*((t*b:ℕ):ℝ)

structure Bounds (C γ η ε : ℝ) : Prop where
  horizon : (a.horizon:ℝ) ≤ C*volume t b m
  separate : a.separate ≤ C*volume t b m
  excess : a.excess ≤ ε*volume t b m
  multipliers : a.multipliers ≤ ε*volume t b m
  count : a.count η ≤ ε*volume t b m
  margin : γ*volume t b m ≤ a.margin

end CutOverlaps.Dictionary.Series

/-! Scale the linear part of the finite estimates by
the total number of letters in the test positions.
The normalised price of a single test is at most the
tolerance once its length is sufficiently large. -/

open Finset Filter MeasureTheory MobiusOverlaps.Cuts
open scoped Classical Topology
namespace CutOverlaps.Dictionary.Series
open Transfer Lags

variable (K : Type*) [Fintype K]

theorem monotone {η : ℝ} (hn : 0 ≤ η) (l : ℕ) {t m B Δ t' m' B' Δ' : ℝ}
    (size : t ≤ t') (count : m ≤ m') (spell : B ≤ B') (excess : Δ ≤ Δ') :
    packets K η l t m B Δ ≤ packets K η l t' m' B' Δ' := by
  have p := extent_nn K
  have q : 0 ≤ Frames.shifts K := by unfold Frames.shifts; positivity
  have r : 0 ≤ Board.factor K := by unfold Board.factor; positivity
  have s : 0 ≤ widthFactor K := by unfold widthFactor; positivity
  have u : 0 ≤ Real.exp 1-1 := Predict.slope_nn
  have v := log_two_pos
  unfold packets
  gcongr

theorem homogeneous (η : ℝ) (l : ℕ) (t m B Δ z : ℝ) :
    packets K η l (t*z) (m*z) (B*z) (Δ*z) = packets K η l t m B Δ*z := by
  unfold packets
  ring

theorem high (η : ℝ) (pos : 0 < η) {d b m : ℕ} (pb : 0 < b)
    (long : 1/η ≤ (d:ℝ)) : (m:ℝ) ≤ η*volume d b m := by
  have le := (div_le_iff₀ pos).mp long
  have cmp : (d:ℝ) ≤ ((d*b:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right d pb
  unfold volume
  linarith only [mul_le_mul_of_nonneg_left
    (le.trans (mul_le_mul_of_nonneg_right cmp pos.le)) (Nat.cast_nonneg m)]

theorem total (m t b : ℕ) : ((8*(t*b)*m:ℕ):ℝ) = 8*volume t b m := by
  unfold volume
  push_cast
  ring

end CutOverlaps.Dictionary.Series
