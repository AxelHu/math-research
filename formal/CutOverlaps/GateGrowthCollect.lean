import CutOverlaps.GateGrowthMean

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

variable (M : Step.Margins (period F) 1 η 1)

theorem collect (pe : 0 < η) (fit : room M A e) (large : 3 ≤ δ/4*F)
    (inc : History.Shift.Mean P Q Z N J F δ ε)
    (bound : 4*ε/δ*N + J + F ≤ η*N)
    {U : Finset ℕ} (sub : U ⊆ Finset.range (N+1)) (many : 2*η*N ≤ U.card)
    (det : ∀ u ∈ U, M.K + A + 1 ≤ N-u ∧ η ≤ Step.contrast μ x (2^(N-u))) :
    η*N*(δ/4*F) ≤ multiplier 1 F M.gain * ((F+e:ℕ) * revenue μ Q x P Z N) := by
  obtain ⟨bad,_,few,ok⟩ := inc
  obtain ⟨E,ran,card,orig⟩ := dense U bad many sub
    (A := A) (fun u hu => by have := (det u hu).1; omega) (few.trans bound)
  have each (m) (hm : m ∈ E) :
      δ/4*F ≤ multiplier 1 F M.gain *
        ∫ s, payment μ Q x (diff Z s) N m (F+e) ∂P := by
    obtain ⟨good,u,hu,rfl⟩ := orig m hm
    have := Finset.mem_range.mp (sub hu)
    obtain ⟨level,signal⟩ := det u hu
    exact mean_charge μ Q x P Z M pe fit (by omega) (by omega) signal large
      (ok _ (ran hm) good).2.2
  have paid := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at paid
  exact (mul_le_mul_of_nonneg_right card (by linarith only [large])).trans
    (paid.trans (mul_le_mul_of_nonneg_left (mean_pay μ Q x P Z N (F+e) ran)
      (multiplier_nn _ _ (M.gain_pos pe))))

def Averaged (N : ℕ) (β c : ℝ) :=
  ∀ {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → ℤ),
    GroupGain.cost μ x ≤ (1-β)*N → c*N ≤ revenue μ Q x P Z N

end CutOverlaps.GateGrowth
