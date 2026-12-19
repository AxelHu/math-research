import JointCap.TubePower

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical
variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C L : ℝ}

namespace Block

variable (B : Block μ K X P η T q v ρ)

def tilted (i : B.family.I) : ℝ :=
  B.factor i / blockMoment B.family B.costs q v

theorem tilted_pos (hb : 1 ≤ blockMoment B.family B.costs q v) (i : B.family.I) :
    0 < B.tilted i := div_pos (B.factor_pos i) (zero_lt_one.trans_le hb)

theorem tilted_le (hb : 1 ≤ blockMoment B.family B.costs q v) (i : B.family.I) :
    B.tilted i ≤ B.factor i := div_le_self (B.factor_pos i).le hb

theorem tilted_sum (hb : 1 ≤ blockMoment B.family B.costs q v) :
    ∑ i, B.tilted i = 1 := by
  unfold tilted
  rw [← Finset.sum_div]
  exact div_self (zero_lt_one.trans_le hb).ne'

def mixture (m : B.family.I → Measure V) : Measure V :=
  ∑ i, ENNReal.ofReal (B.tilted i) • (m i).map (B.family.atPoint i)

variable [BorelSpace V]

theorem mixture_apply (m : B.family.I → Measure V) {s : Set V} (hs : MeasurableSet s) :
    B.mixture m s = ∑ i, ENNReal.ofReal (B.tilted i) * m i (B.family.atPoint i ⁻¹' s) := by
  simp only [mixture, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (B.family.measurable_atPoint _) hs]

theorem mixture_prob (hb : 1 ≤ blockMoment B.family B.costs q v)
    (m : B.family.I → Measure V) (hp : ∀ i, IsProbabilityMeasure (m i)) :
    IsProbabilityMeasure (B.mixture m) := by
  constructor
  rw [B.mixture_apply m MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (B.tilted_pos hb i).le),
    B.tilted_sum hb, ENNReal.ofReal_one]

theorem mixture_carrier (hX : MeasurableSet X)
    (m : B.family.I → Measure V) (hs : ∀ i, ∀ᵐ x ∂m i, x ∈ X) :
    ∀ᵐ x ∂B.mixture m, x ∈ X := by
  change B.mixture m (Xᶜ) = 0
  rw [B.mixture_apply m hX.compl]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : m i (B.family.atPoint i ⁻¹' Xᶜ) = 0 := by
    change ∀ᵐ x ∂m i, B.family.atPoint i x ∈ X
    exact (hs i).mono fun x hx => B.preserves i hx
  rw [hz, mul_zero]

theorem mixture_real (hb : 1 ≤ blockMoment B.family B.costs q v)
    (m : B.family.I → Measure V) (hp : ∀ i, IsProbabilityMeasure (m i))
    {s : Set V} (hs : MeasurableSet s) :
    (B.mixture m).real s = ∑ i, B.tilted i * (m i).real (B.family.atPoint i ⁻¹' s) := by
  change (B.mixture m s).toReal = _
  rw [B.mixture_apply m hs, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (B.tilted_pos hb i).le]
      rfl
  · exact fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end Block

end JointCap
