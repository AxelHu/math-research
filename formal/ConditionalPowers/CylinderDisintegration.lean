import ConditionalPowers.ConditionalKernel
import ConditionalPowers.CylinderBall

/-! The lower conditional ball inequality for a real disintegration,
after a stopped-cylinder density estimate is known. -/
namespace ConditionalPowers.CylinderDisintegration

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

variable {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Nonempty Ω] [MeasurableSpace Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def goodAddresses {ι : ℕ → Type*} (cell : ∀ n, Ω → ι n)
    (g : ∀ n, ι n → Y → ℝ≥0∞) (threshold : ℕ → ℝ≥0∞) (y : Y) (m : ℕ) : Set Ω :=
  {x | ∀ n ≥ m, g n (cell n x) y ≤ threshold n}

omit [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Y] in
theorem goodAddresses_measurable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (cell : ∀ n, Ω → ι n)
    (hCell : ∀ n i, MeasurableSet {x | cell n x=i})
    (g : ∀ n, ι n → Y → ℝ≥0∞) (threshold : ℕ → ℝ≥0∞) (y : Y) (m : ℕ) :
    MeasurableSet (goodAddresses cell g threshold y m) := by
  have hEq (n : ℕ) : {x : Ω | g n (cell n x) y ≤ threshold n} =
      ⋃ i : ι n, {x : Ω | cell n x=i} ∩ {_x : Ω | g n i y ≤ threshold n} := by
    ext x; simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun hx => ⟨cell n x,rfl,hx⟩, fun ⟨i,hi,hg⟩ => hi.symm ▸ hg⟩
  unfold goodAddresses
  simp only [setOf_forall]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _
  rw [hEq]
  exact MeasurableSet.iUnion fun i => (hCell n i).inter
    (measurableSet_le measurable_const measurable_const)

open ConditionalKernel CylinderBall

/-- Each good piece has the ball-mass estimate with the paper's
enlargement factor. The pieces exhaust the actual conditional address
law. The source projection need not be one-to-one; each restriction
is taken on the address space before its image is formed. -/
theorem ae_good_fibre_ball_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → Y) (hF : Measurable F) (G : Ω → X) (hG : Measurable G)
    (base : Measure Y) [SigmaFinite base] (density : Y → ℝ≥0∞)
    (hDensity : Measurable density) (hLaw : μ.map F = base.withDensity density)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)] (cell : ∀ n, Ω → ι n)
    (hCell : ∀ n i, MeasurableSet {x | cell n x=i})
    (g : ∀ n, ι n → Y → ℝ≥0∞) (hg : ∀ n i, Measurable (g n i))
    (hLawCell : ∀ n i, (μ.restrict {x | cell n x=i}).map F =
      base.withDensity (fun y => μ {x | cell n x=i} * g n i y))
    (r : ℕ → ℝ) (D : ℝ)
    (hDiam : ∀ n x a, cell n x = cell n a → dist (G a) (G x) ≤ D*r n)
    (threshold : ℕ → ℝ≥0∞)
    (hTail : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, g n (cell n x) (F x) ≤ threshold n) :
    ∀ᵐ y ∂μ.map F, density y ≠ 0 ∧ density y ≠ ∞ ∧
      (∀ᵐ x ∂condDistrib id F μ y, ∃ m, x ∈ goodAddresses cell g threshold y m) ∧
      ∀ m n, m ≤ n → ∀ z : X,
        (((condDistrib id F μ y).restrict (goodAddresses cell g threshold y m)).map G)
          (ball z (r n)) ≤ (threshold n/density y)*(μ.map G) (ball z ((1+D)*r n)) := by
  let Bad (n : ℕ) := {p : Y × Ω | threshold n < g n (cell n p.2) p.1}
  have hBad n : MeasurableSet (Bad n) := by
    have he : Bad n = ⋃ i : ι n, {y : Y | threshold n < g n i y} ×ˢ
        {x : Ω | cell n x=i} := by
      ext p; simp only [Bad,mem_setOf_eq,mem_iUnion,mem_prod]
      exact ⟨fun h => ⟨cell n p.2,h,rfl⟩, fun ⟨i,hi,he⟩ => he.symm ▸ hi⟩
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_lt measurable_const (hg n i)).prod (hCell n i)
  have hGood := ae_condDistrib_eventually_good μ hF Bad hBad <|
    hTail.mono fun _ hx => hx.mono fun _ hn => not_lt.mpr hn
  have hNz := condDistrib_density_formula μ hF MeasurableSet.univ base density density
    hDensity hDensity hLaw (by simpa only [Measure.restrict_univ] using hLaw)
  have hAll : ∀ᵐ y ∂μ.map F, ∀ n i, condDistrib id F μ y {x | cell n x=i} =
      (μ {x | cell n x=i} * g n i y) / density y := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro i
    exact (condDistrib_density_formula μ hF (hCell n i) base density _
      hDensity ((hg n i).const_mul _) hLaw (hLawCell n i)).mono fun _ h => h.2.2
  filter_upwards [hGood,hAll,hNz] with y hGood hAll hNz
  refine ⟨hNz.1,hNz.2.1,hGood.mono (fun x ⟨m,h⟩ => ⟨m,fun n hn => le_of_not_gt (h n hn)⟩),?_⟩
  intro m n hn z
  refine mass_bound_of_cells μ _ G hG (cell n) (hCell n) _ z _ ?_
    (near_of_diameter G (cell n) z (r n) D (hDiam n))
  intro x hx
  rw [hAll n (cell n x),mul_div_assoc,mul_comm]
  exact mul_le_mul_left (ENNReal.div_le_div_right (hx n hn) _) _

end ConditionalPowers.CylinderDisintegration
