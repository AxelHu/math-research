import CutOverlaps.HistoryOrientMean

/-! Every well-separated observation of the old noise is paid
for, up to the set of levels with low entropy increments. -/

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

open PlaneGain (Code pairDelta Fits)
variable (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q]
    (proj : Code) (x : X → GridPoint) (P : Measure S) [IsProbabilityMeasure P]
    (Z : S → Bool → Y → ℂ)

variable (w : S → Y → ℂ) (Z₀ : (S × Bool) → Bool → Y → ℂ)

def Mean (N J F : ℕ) (δ ε : ℝ) :=
  ∃ bad : Finset ℕ, bad ⊆ Finset.range N ∧ (bad.card:ℝ) ≤ 4*ε/δ*N + J + F ∧
    ∀ m ∈ Finset.range N, m ∉ bad →
      J ≤ m ∧ m+F ≤ N ∧ δ/2*F ≤ ∫ s, increment Q w m F s ∂P

theorem collect (M : Choice a h η F)
    (geom : ∀ s, Frame (w s) (vectors Z₀ s) a h)
    (pa : 0 < a) (ph : 0 < h) (pe : 0 < η)
    (fit : Ready M A e) (large : 5 ≤ δ/4*F)
    (inc : Mean Q P w N J F δ ε)
    (bound : 4*ε/δ*N + J + F ≤ η*N)
    {U : Finset ℕ} (sub : U ⊆ Finset.range (N+1)) (many : 2*η*N ≤ U.card)
    (det : ∀ u ∈ U, M.K + A + 1 ≤ N-u ∧ η ≤ contrast μ x (2^(N-u)))
    (kept : ∀ s, Fits proj x N (pairDelta Z₀ s)) :
    η*N*(δ/4*F) ≤
      2 * multiplier 2 F M.gain * ((F+e:ℕ) * revenue μ Q proj x (P.prod coin) Z₀ N) := by
  obtain ⟨bad,_,few,ok⟩ := inc
  obtain ⟨E,ran,card,orig⟩ := GateGrowth.dense U bad many sub
    (A := A) (fun u hu => by have := (det u hu).1; omega) (few.trans bound)
  have each (m) (hm : m ∈ E) :
      δ/4*F ≤ 2 * multiplier 2 F M.gain * average μ Q proj x P w Z₀ N m (F+e) := by
    obtain ⟨good,u,hu,rfl⟩ := orig m hm
    have := Finset.mem_range.mp (sub hu)
    obtain ⟨depth,signal⟩ := det u hu
    exact mean_charge μ Q proj x P w Z₀ M geom pa ph pe fit (by omega) (by omega)
      signal kept large (ok _ (ran hm) good).2.2
  have paid := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at paid
  exact (mul_le_mul_of_nonneg_right card (by linarith only [large])).trans
    (paid.trans (mul_le_mul_of_nonneg_left (mean_pay μ Q proj x P w Z₀ N (F+e) ran)
      (mul_nonneg (by norm_num) (multiplier_nn _ _ M.gain_pos))))

end CutOverlaps.History.Oriented
