import CutOverlaps.HistoryTailSparse

/-! Localized lower information. Testing the actual heavy event is
legitimate because the covering estimate holds for arbitrary target
lists. Only the absolute loss of one binary flag is charged. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

open Angles
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure unitInterval} [IsProbabilityMeasure ν] {u N : ℕ}

theorem lower_rare {X Y : Cells Ω} (t : ℝ) (nn : 0 ≤ t) (rare : μ.real (heavy μ X Y t) ≤ c) :
    Lower μ X Y t (1+c*t) := by
  intro E mE
  let H := heavy μ X Y t
  let V := E ∩ Hᶜ
  have mV : MeasurableSet V := mE.inter (heavy_measurable _ _ _ _).compl
  have sub : E ⊆ V ∪ H := by
    intro x hx
    by_cases h : x ∈ H
    · exact Or.inr h
    exact Or.inl ⟨hx,h⟩
  have mass := (measureReal_mono (μ := μ) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl rare))
  have score_nn : 0 ≤ᵐ[μ] score μ univ X Y := by
    filter_upwards [live_ae μ (Y.pair X)] with x hx
    simp only [score,pointCost,univ_inter,Pi.zero_apply]
    exact sub_nonneg.mpr (bits_mono hx (measureReal_mono inter_subset_left))
  have inside : μ.real V * t ≤ ∫ x in E, score μ univ X Y x ∂μ := by
    refine (cost (μ := μ) (X := X) (Y := Y) mV (fun _ h => not_lt.mp h.2)).trans ?_
    exact setIntegral_mono_set (score_integrable _ _ _ _).integrableOn (ae_restrict_of_ae score_nn)
      (Eventually.of_forall fun _ h => h.1)
  linarith only [mul_le_mul_of_nonneg_right mass nn,inside,restricted (μ := μ) mE X Y]

theorem Sparse.lower (h : Sparse G ν d e) (cap : d ≤ 1) (ee : 0 ≤ e) (below : d ≤ b)
    (tiny : 3*period n ≤ c) (u N : ℕ) :
    Lower ν (bins (u+N)) (bins u) (b*N) ((b-d+c)*N+e+n+1) := by
  have nn := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (period_pos n).le).trans tiny
  have err : 0 ≤ b*N - (d*N-e-n) :=
    by linarith only [mul_le_mul_of_nonneg_right below (Nat.cast_nonneg N),ee,
      Nat.cast_nonneg (α := ℝ) n]
  intro E mE
  have price := mul_le_of_le_one_left err
    (show ν.real E ≤ 1 from (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have le : d*N-e-n ≤ (N:ℝ) := by
    linarith only [mul_le_of_le_one_left (Nat.cast_nonneg N) cap,ee,Nat.cast_nonneg (α := ℝ) n]
  rcases le_or_gt 0 (d*N-e-n) with pos | neg
  · have paid := lower_rare _ pos ((h.rare u N n pos).trans tiny) E mE
    linarith only [price,paid,mul_le_mul_of_nonneg_left le nn]
  have credit := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ν.real E from measureReal_nonneg) neg.le
  linarith only [price,credit,entropy_nonneg ν mE (bins (u+N)) (bins u),
    mul_nonneg nn (Nat.cast_nonneg (α := ℝ) N)]

end CutOverlaps.History.Tail
