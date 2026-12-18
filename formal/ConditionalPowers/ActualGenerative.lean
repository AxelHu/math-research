import ConditionalPowers.ActualSlopes

/-! Match the weighted cylinder tail and the actual disintegration to the
exponential data used for the lower conditional local-slope theorem. -/
noncomputable section
namespace ConditionalPowers.ActualGenerative

open MeasureTheory ProbabilityTheory Filter Metric Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
open ConditionalPowers.FibreMeasure ConditionalPowers.CylinderDisintegration

variable {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Weighted L¹ control by bounded low-pass approximations implies the
conditional ball inequality on almost every observation fibre. The
densities are those of the source's actual stopped cylinders. -/
theorem ae_discrete_ball_data_from_L1_tail (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → Y) (hF : Measurable F) (G : Ω → X) (hG : Measurable G)
    (base : Measure Y) [SigmaFinite base] (density : Y → ℝ≥0∞)
    (hDensity : Measurable density) (hLaw : μ.map F = base.withDensity density)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (cell : ∀ n, Ω → ι n)
    (hCell : ∀ n i, MeasurableSet {x | cell n x=i})
    (g a : ∀ n, ι n → Y → ℝ) (hg : ∀ n i, Measurable (g n i))
    (p : ∀ n, ι n → ℝ≥0) (B : ℕ → ℝ) (s C : ℝ)
    (hp : ∀ n i, μ {x | cell n x=i} = (p n i : ℝ≥0∞))
    (hB : ∀ n, 2*B n ≤ Real.exp (s*n)) (ha : ∀ n i y, a n i y ≤ B n)
    (hCellLaw : ∀ n i, (μ.restrict {x | cell n x=i}).map F =
      base.withDensity (fun y => (p n i : ℝ≥0∞) * ENNReal.ofReal (g n i y)))
    (hErrors : (∑' n, ∑ i : ι n, 2*(p n i:ℝ≥0∞)*(∫⁻ y, ‖g n i y-a n i y‖ₑ ∂base)) ≠ ∞)
    (hDiam : ∀ n x v, cell n x=cell n v → dist (G v) (G x) ≤ C*Real.exp (-(n:ℝ))) :
    ∀ᵐ y ∂μ.map F,
      ∃ (S : ℕ → Set Ω) (Dy : ℝ), 0 < Dy ∧
      (∀ᵐ x ∂condDistrib id F μ y, x ∈ ⋃ m,S m) ∧
      ∀ m z, ∀ᶠ n : ℕ in atTop,
        (((condDistrib id F μ y).restrict (S m)).map G).real (ball z (Real.exp (-(n:ℝ)))) ≤
          Dy*Real.exp (s*n)*(μ.map G).real (ball z ((1+C)*Real.exp (-(n:ℝ)))) := by
  let g' (n : ℕ) (i : ι n) (y : Y) := ENNReal.ofReal (g n i y)
  let T (n : ℕ) := ENNReal.ofReal (Real.exp (s*n))
  have hTail := ConditionalPowers.ConditionalTail.ae_eventually_cylinder_density μ base ι
    F hF cell g a hg p B (fun n => Real.exp (s*n)) hB ha hCellLaw hErrors
  have hTail' : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, g' n (cell n x) (F x) ≤ T n :=
    hTail.mono fun _ hx => hx.mono fun _ hn => ENNReal.ofReal_le_ofReal hn
  have hCells (n : ℕ) (i : ι n) : (μ.restrict {x | cell n x=i}).map F =
      base.withDensity (fun y => μ {x | cell n x=i} * g' n i y) := by
    simpa only [hp,g'] using hCellLaw n i
  have hE := ae_good_fibre_ball_bounds μ F hF G hG base density hDensity hLaw ι cell hCell
    g' (fun n i => (hg n i).ennreal_ofReal) hCells (fun n => Real.exp (-(n:ℝ))) C hDiam T hTail'
  filter_upwards [hE] with y ⟨hy0,hyTop,hCover,hBall⟩
  let Dy := (density y).toReal⁻¹
  have hDy : 0<Dy := inv_pos.mpr (ENNReal.toReal_pos hy0 hyTop)
  refine ⟨fun m => goodAddresses cell g' T y m,Dy,hDy,?_,?_⟩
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
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_div,T,Dy,div_eq_mul_inv,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),mul_comm (Real.exp (s*n)) ((density y).toReal⁻¹)] using hr


/-- The measure-side conditional dimension conclusion of the
Section 5 argument for a Lipschitz observation on the source image.
The hypotheses are the exact source dimension, the observation
density, the cylinder densities, and the weighted L¹ cutoff
estimate with arbitrarily small losses. -/
theorem ae_exact_from_weighted_tails [SecondCountableTopology X] [HasBesicovitchCovering X]
    {k : ℕ} {L : ℝ≥0} (μ : Measure Ω) [IsFiniteMeasure μ] (G : Ω → X) (hG : Measurable G)
    (f : X → Fin k → ℝ) (hf : LipschitzWith L f)
    {t : ℝ} (ht : (k:ℝ) ≤ t) (hExact : exactLocal (μ.map G) t)
    (density : (Fin k → ℝ) → ℝ≥0∞) (hDensity : Measurable density)
    (hLaw : μ.map (f ∘ G) = volume.withDensity density)
    (ι : ℕ → ℕ → Type*) [∀ j n, Fintype (ι j n)] (cell : ∀ j n, Ω → ι j n)
    (hCell : ∀ j n i, MeasurableSet {x | cell j n x=i})
    (g a : ∀ j n, ι j n → (Fin k → ℝ) → ℝ) (hg : ∀ j n i, Measurable (g j n i))
    (p : ∀ j n, ι j n → ℝ≥0) (B : ℕ → ℕ → ℝ) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hp : ∀ j n i, μ {x | cell j n x=i} = (p j n i : ℝ≥0∞))
    (hB : ∀ j n, 2*B j n ≤ Real.exp (((k:ℝ)+1/((j:ℝ)+1))*n))
    (ha : ∀ j n i y, a j n i y ≤ B j n)
    (hCellLaw : ∀ j n i, (μ.restrict {x | cell j n x=i}).map (f ∘ G) =
      volume.withDensity (fun y => (p j n i : ℝ≥0∞) * ENNReal.ofReal (g j n i y)))
    (hErrors : ∀ j, (∑' n, ∑ i : ι j n,
      2*(p j n i:ℝ≥0∞)*(∫⁻ y, ‖g j n i y-a j n i y‖ₑ)) ≠ ∞)
    (hDiam : ∀ j n x v, cell j n x=cell j n v → dist (G v) (G x) ≤ C j*Real.exp (-(n:ℝ))) :
    ∀ᵐ y ∂μ.map (f ∘ G), exactLocal ((condDistrib id (f ∘ G) μ y).map G) (t-k) := by
  have hAC : μ.map (f ∘ G) ≪ volume := hLaw ▸ withDensity_absolutelyContinuous _ _
  apply ConditionalPowers.ActualSlopes.ae_exact_actual μ G hG f hf hExact ht hAC
  intro j
  have hF : Measurable (f ∘ G) := hf.continuous.measurable.comp hG
  have H := ae_discrete_ball_data_from_L1_tail μ (f ∘ G) hF G hG volume density hDensity hLaw
    (ι j) (cell j) (hCell j) (g j) (a j) (hg j) (p j) (B j) ((k:ℝ)+1/((j:ℝ)+1)) (C j)
    (hp j) (hB j) (ha j) (hCellLaw j) (hErrors j) (hDiam j)
  exact H.mono fun _ ⟨S,D,hD,hCover,hB⟩ => ⟨S,D,1+C j,hD,by linarith [hC j],hCover,hB⟩

end ConditionalPowers.ActualGenerative
