import CutOverlaps.GateGrowthCharge
import CutOverlaps.GateGrowthDensity

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CutOverlaps.GateGrowth
open Cells Phase GroupGain DistinctPressure.PacketGain.Clock

variable {X Y S : Type}
    [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (x : X → ℤ) (y : Y → ℝ) {N L m k F A u e : ℕ} {η β δ ε : ℝ}


variable (P : Measure S) [IsProbabilityMeasure P] (Z : S → Bool → Y → ℝ)
    {J : ℕ} {c : ℝ}

def diff (s : S) (t : Y) := Z s false t - Z s true t

def revenue (N : ℕ) :=
  (∫ s, joined μ Q x (fun t => bin N (diff Z s t)) ∂P) - GroupGain.cost μ x

theorem mean_pay (N k : ℕ) {E : Finset ℕ} (sub : E ⊆ Finset.range N) :
    (∑ m ∈ E, ∫ s, payment μ Q x (diff Z s) N m k ∂P) ≤
      k * revenue μ Q x P Z N := by
  have h (s : S) : (∑ m ∈ E, payment μ Q x (diff Z s) N m k) ≤
      k * (joined μ Q x (fun t => bin N (diff Z s t)) - GroupGain.cost μ x) :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => payment_nn _ _ _ _ _ _ _)).trans (payments _ _ _ _ _ _)
  have a := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite h
  rw [integral_finset_sum _ (fun i _ => Integrable.of_finite),integral_const_mul,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
    one_smul] at a
  exact a

variable (M : Step.Margins (period F) 1 η 1)

theorem mean_charge (pe : 0 < η) (fit : room M A e) (le : u ≤ N)
    (level : M.K ≤ N-u) (signal : η ≤ Step.contrast μ x (2^(N-u)))
    (large : 3 ≤ δ/4*F)
    (inc : δ/2*F ≤ ∫ s, History.Shift.increment Q Z (u+A) F s ∂P) :
    δ/4*F ≤ multiplier 1 F M.gain *
      ∫ s, payment μ Q x (diff Z s) N (u+A) (F+e) ∂P := by
  have h (s : S) : History.Shift.increment Q Z (u+A) F s ≤
      3 + multiplier 1 F M.gain * payment μ Q x (diff Z s) N (u+A) (F+e) :=
    charged μ Q x (diff Z s) M pe fit le level signal
  have a := inc.trans (integral_mono Integrable.of_finite Integrable.of_finite h)
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul] at a
  linarith only [large,a]

end CutOverlaps.GateGrowth
