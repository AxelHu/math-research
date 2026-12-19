import ConditionalPowers.ActualSlopes
import ConditionalPowers.SupportedBall

/-! Match the weighted cylinder tail and the actual disintegration to the
exponential data used for the lower conditional local-slope theorem. -/
noncomputable section
namespace ConditionalPowers.SupportedPrefactor

open MeasureTheory ProbabilityTheory Filter Metric Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
open ConditionalPowers.FibreMeasure ConditionalPowers.CylinderDisintegration

variable {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Weighted L¹ control by bounded low-pass approximations implies the
conditional ball inequality on almost every observation fibre. The
densities are those of the source's actual stopped cylinders. -/
theorem from_tail (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → Y) (hF : Measurable F) (G : Ω → X) (hG : Measurable G)
    (base : Measure Y) [SigmaFinite base] (density : Y → ℝ≥0∞)
    (hDensity : Measurable density) (hLaw : μ.map F = base.withDensity density)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (cell : ∀ n, Ω → ι n)
    (hCell : ∀ n i, MeasurableSet {x | cell n x=i})
    (g a : ∀ n, ι n → Y → ℝ) (hg : ∀ n i, Measurable (g n i))
    (p : ∀ n, ι n → ℝ≥0) (B : ℕ → ℝ) (s C A : ℝ) (hA : 0 < A)
    (hp : ∀ n i, μ {x | cell n x=i} = (p n i : ℝ≥0∞))
    (hB : ∀ n, 2*B n ≤ A*Real.exp (s*n)) (ha : ∀ n i y, a n i y ≤ B n)
    (hCellLaw : ∀ n i, (μ.restrict {x | cell n x=i}).map F =
      base.withDensity (fun y => (p n i : ℝ≥0∞) * ENNReal.ofReal (g n i y)))
    (hErrors : (∑' n, ∑ i : ι n, 2*(p n i:ℝ≥0∞)*(∫⁻ y, ‖g n i y-a n i y‖ₑ ∂base)) ≠ ∞)
    (W : Set Ω) (hW : MeasurableSet W) (hFull : ∀ᵐ x ∂μ,x∈W)
    (hDiam : ∀ n, ∀ x∈W, ∀ v∈W, cell n x=cell n v → dist (G v) (G x) ≤ C*Real.exp (-(n:ℝ))) :
    ∀ᵐ y ∂μ.map F,
      ∃ (S : ℕ → Set Ω) (Dy : ℝ), 0 < Dy ∧
      (∀ᵐ x ∂condDistrib id F μ y, x ∈ ⋃ m,S m) ∧
      ∀ m z, ∀ᶠ n : ℕ in atTop,
        (((condDistrib id F μ y).restrict (S m)).map G).real (ball z (Real.exp (-(n:ℝ)))) ≤
          Dy*Real.exp (s*n)*(μ.map G).real (ball z ((1+C)*Real.exp (-(n:ℝ)))) := by
  let g' (n : ℕ) (i : ι n) (y : Y) := ENNReal.ofReal (g n i y)
  let T (n : ℕ) := ENNReal.ofReal (A*Real.exp (s*n))
  have hTail := ConditionalPowers.ConditionalTail.ae_eventually_cylinder_density μ base ι
    F hF cell g a hg p B (fun n => A*Real.exp (s*n)) hB ha hCellLaw hErrors
  have hTail' : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, g' n (cell n x) (F x) ≤ T n :=
    hTail.mono fun _ hx => hx.mono fun _ hn => ENNReal.ofReal_le_ofReal hn
  have hCells (n : ℕ) (i : ι n) : (μ.restrict {x | cell n x=i}).map F =
      base.withDensity (fun y => μ {x | cell n x=i} * g' n i y) := by
    simpa only [hp,g'] using hCellLaw n i
  have hE := ConditionalPowers.SupportedBall.ae_bounds μ F hF G hG base density hDensity hLaw ι cell hCell
    g' (fun n i => (hg n i).ennreal_ofReal) hCells (fun n => Real.exp (-(n:ℝ))) C W hW hFull hDiam T hTail'
  filter_upwards [hE] with y ⟨hy0,hyTop,hCover,hBall⟩
  let Dy := A*(density y).toReal⁻¹
  have hDy : 0<Dy := mul_pos hA (inv_pos.mpr (ENNReal.toReal_pos hy0 hyTop))
  refine ⟨fun m => goodAddresses cell g' T y m ∩ W,Dy,hDy,?_,?_⟩
  · exact hCover.mono fun _ ⟨m,hm⟩ => mem_iUnion.mpr ⟨m,hm⟩
  · intro m z
    rw [Filter.eventually_atTop]
    refine ⟨m,fun n hnm => ?_⟩
    have h := hBall m n hnm z
    have hne : (T n/density y)*(μ.map G) (ball z ((1+C)*Real.exp (-(n:ℝ)))) ≠ ∞ := by
      exact ENNReal.mul_ne_top
        (by rw [div_eq_mul_inv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hy0))
        (measure_ne_top _ _)
    have hr := ENNReal.toReal_mono hne h
    simp only [ENNReal.toReal_mul,T,div_eq_mul_inv,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (mul_nonneg hA.le (Real.exp_nonneg _))] at hr
    change _ ≤ (A * (density y).toReal⁻¹) * Real.exp (s*n) * _
    simpa only [mul_right_comm A (Real.exp (s*n))] using hr

#print axioms from_tail
end ConditionalPowers.SupportedPrefactor
