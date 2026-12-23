import CutOverlaps.GateGrowthIncrement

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

theorem affine (inc : Averaged Q P Z N β c) (hb : 0 ≤ β) (hc : 0 ≤ c) :
    c * ((1-β)*N - GroupGain.cost μ x) ≤ revenue μ Q x P Z N := by
  by_cases low : GroupGain.cost μ x ≤ (1-β)*N
  · have h : (1-β)*N - GroupGain.cost μ x ≤ N := by
      linarith only [cost_nonneg μ x,mul_nonneg hb (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    exact (mul_le_mul_of_nonneg_left h hc).trans (inc μ x low)
  refine (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (le_of_not_ge low))).trans ?_
  have h := integral_mono (μ := P) (integrable_const (GroupGain.cost μ x)) Integrable.of_finite
    (fun s => joined_ge μ Q x (fun t => bin N (diff Z s t)))
  rw [integral_const,probReal_univ,one_smul] at h
  exact sub_nonneg.mpr h

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] in
theorem pair (a : S) (N : ℕ) :
    joined (μ.prod μ) Q (gap x x) (fun t => bin N (diff Z a t)) -
        GroupGain.cost (μ.prod μ) (gap x x) ≤
      2 * ((∫ i, joined μ Q x (entry N Z (a,i)) ∂coin) - GroupGain.cost μ x) + 1 := by
  rw [coin_mean]
  have b := carry_difference ((μ.prod μ).prod Q) N
    (fun z => gap x x z.1) (fun z => Z a false z.2) (fun z => Z a true z.2)
  have k := coupled_bound μ μ Q x x (entry N Z (a,false)) (entry N Z (a,true))
  have combine {y z d p q u : ℝ} (h : y ≤ z + 1)
      (l : z - d ≤ p + q - (u + u)) :
      y - d ≤ 2 * ((p+q)/2 - u) + 1 := by linarith
  exact combine b k

theorem step (inc : Averaged Q P Z N β c) (hb : 0 ≤ β) (hc : 0 ≤ c) :
    c * ((1-β)*N - GroupGain.cost (μ.prod μ) (gap x x)) ≤
      2 * ((∫ s, joined μ Q x (entry N Z s) ∂(P.prod coin)) - GroupGain.cost μ x) + 1 := by
  have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
    (fun a => pair μ Q x Z a N)
  rw [integral_prod _ Integrable.of_finite]
  refine (affine (μ.prod μ) Q (gap x x) P Z inc hb hc).trans ?_
  simpa only [revenue,integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul] using h

end CutOverlaps.GateGrowth
