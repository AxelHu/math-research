import CutOverlaps.FractionCross

/-! A uniform bound over the entire tail of a finite-history
martingale. The increasing finite union of first crossings
has a limit determined by the remaining variance. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Cells Ω} {U : Set Ω} {δ ε : ℝ}

def energy (μ : Measure Ω) (Y : ℕ → Cells Ω) (U : Set Ω) (n : ℕ) :=
  ∫ x, (fraction μ (Y n) U x)^2 ∂μ

theorem energy_mono (μ : Measure Ω) [IsFiniteMeasure μ]
    (inc : ∀ i j : ℕ, i ≤ j → (Y j).refines (Y i)) (mU : MeasurableSet U) :
    Monotone (energy μ Y U) := by
  intro i j le
  apply sub_nonneg.mp
  unfold energy
  rw [←fraction_difference (inc i j le) mU]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem energy_bounded : BddAbove (range (energy μ Y U)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  have cmp := integral_mono ((fraction_known μ (Y i) U).square.integrable μ)
    (integrable_const (1:ℝ)) (show ∀ x, (fraction μ (Y i) U x)^2 ≤ 1 from
      fun x => pow_le_one₀ (fraction_nonneg _ _ _ _) (fraction_le_one _ _ _ _))
  exact cmp.trans_eq (by simp)

def excursions (μ : Measure Ω) (Y : ℕ → Cells Ω) (U : Set Ω) (δ : ℝ) (n : ℕ) :=
  ⋃ k, rising μ Y U δ n k

theorem excursion_small (μ : Measure Ω) [IsProbabilityMeasure μ]
    (inc : ∀ i j : ℕ, i ≤ j → (Y j).refines (Y i)) (mU : MeasurableSet U)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, μ.real (excursions μ Y U δ n) ≤ ε := by
  let M := ⨆ n, energy μ Y U n
  have lt : M-ε*δ^2 < M := sub_lt_self _ (by positivity)
  have lim := tendsto_atTop_ciSup (energy_mono μ inc mU) energy_bounded
  filter_upwards [lim.eventually (lt_mem_nhds lt)] with n near
  have mono : Monotone (rising μ Y U δ n) := by
    rintro i j ij x ⟨l,left,right,hit⟩
    exact ⟨l,left,by omega,hit⟩
  have conv := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ := μ) mono)
  refine le_of_tendsto conv (Eventually.of_forall fun k => ?_)
  have x := rising_bound (μ := μ) inc mU hd n k
  have it := ((fraction_known μ (Y (n+k)) U).sub
    ((fraction_known μ (Y n) U).mono (inc _ _ (by omega)))).square.integrable μ
  have bound := x.trans (setIntegral_le_integral it (ae_of_all _ (fun _ => sq_nonneg _)))
  rw [fraction_difference (inc n (n+k) (by omega)) mU] at bound
  have top : energy μ Y U (n+k) ≤ M := le_ciSup energy_bounded _
  change M - ε*δ^2 < energy μ Y U n at near
  change μ.real (rising μ Y U δ n k) * δ^2 ≤ energy μ Y U (n+k) - energy μ Y U n at bound
  change μ.real (rising μ Y U δ n k) ≤ ε
  apply le_of_mul_le_mul_right _ (show 0 < δ^2 by positivity)
  linarith only [bound,near,top]

end CutOverlaps.Cells
