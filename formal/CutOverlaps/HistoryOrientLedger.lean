import CutOverlaps.HistoryOrientBatch
import CutOverlaps.HistoryShiftMean
import CutOverlaps.HistoryScanResize

/-! Sliding the two-coordinate readout by exact dyadic dilations.
The deficit is kept as a functional on entropy profiles. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Step.Plane
open DistinctPressure.PacketGain.Clock (Inspect light light_pair light_mass
  light_meas pay_heavy multiplier multiplier_nn split_period)
variable {X Y S : Type}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {N L m k F A u e J : ℕ} {a h η β δ ε c : ℝ}

open Shift (env inside slide exceptional)
variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ] (f : Y → W → ℂ)

def gap (q : ℕ → ℝ) (J : ℕ) (δ : ℝ) (v : ℕ) :=
  max 0 (δ*J - (q (v+J)-q v))

def deficit (q : ℕ → ℝ) (N J : ℕ) (δ : ℝ) :=
  ∑ v ∈ Finset.range N, gap q J δ v

def loss (q : ℕ → ℝ) (J F : ℕ) (δ : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range F, gap q J δ (m+1-J+i)

theorem low (q : ℕ → ℝ) (F : ℕ) (δ : ℝ) (le : J ≤ m) :
    F*(δ*J) ≤
      (∑ j : Fin J, (q (m+F-j.val) - q (m-j.val))) +
        loss q J F δ m := by
  rw [slide _ _ le,loss,←Finset.sum_add_distrib]
  refine le_trans (le_of_eq (by simp : (F:ℝ)*(δ*J) =
    ∑ _ ∈ Finset.range F, δ*J)) ?_
  exact Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mp (le_max_right _ _)

theorem loss_bound (q : ℕ → ℝ) (N J F : ℕ) (δ : ℝ) (pos : 0 < J) :
    (∑ m ∈ inside N J F, loss q J F δ m) ≤ F * deficit q N J δ := by
  unfold loss
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => deficit q N J δ) ?_).trans_eq (by simp)
  intro i hi
  have hi := Finset.mem_range.mp hi
  let f := fun m => m+1-J+i
  have inj : Set.InjOn f ↑(inside N J F) := by
    intro x hx y hy eq
    have := (Finset.mem_Ico.mp hx).1
    have := (Finset.mem_Ico.mp hy).1
    unfold f at eq
    omega
  have sub : (inside N J F).image f ⊆ Finset.range N := by
    intro z hz
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hm
    apply Finset.mem_range.mpr
    unfold f
    omega
  change _ ≤ ∑ i ∈ Finset.range N, gap q J δ i
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => le_max_left _ _))
  rw [Finset.sum_image inj]

def samples (J : ℕ) (s : (X × Y) × Fin J) (w : W) :=
  (period s.2.val : ℂ) * f s.1.2 w

theorem rescale (j m : ℕ) (z : ℂ) :
    planeBin (m+j) ((period j : ℂ) * z) = planeBin m z := by
  simp only [planeBin, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    ← GateGrowth.bin_digit,Sets.Scan.resize]

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem shifted (s : (X × Y) × Fin J) (le : J ≤ m) :
    level τ (samples f J s) m = level τ (f s.1.2) (m-s.2.val) := by
  unfold level
  refine congrArg (Dictionary.price τ) (funext fun w => ?_)
  have ok := s.2.isLt.le.trans le
  have h := rescale s.2.val (m-s.2.val) (f s.1.2 w)
  rw [Nat.sub_add_cancel ok] at h
  exact h

end CutOverlaps.History.Oriented
