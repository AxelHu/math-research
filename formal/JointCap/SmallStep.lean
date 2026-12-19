import JointCap.SmallPart

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable {P : V →L[ℝ] Y} {t : ℝ}

omit [MeasurableSpace V] in
theorem childFactor_reverse (a : Family V) (c : a.I → ℝ) (i : a.I)
    (q v T t x : ℝ) :
    childFactor a c q v i * (x * exp ((1 - q) * (v * (T - (t - a.duration i))))) =
      a.p i * exp ((q - 1) * log (a.p i / c i)) * x * exp ((1 - q) * (v * (T - t))) := by
  unfold childFactor
  rw [mul_mul_mul_comm (a.p i), ← exp_add, show
    (q - 1) * (v * a.duration i + log (a.p i / c i)) +
        (1 - q) * (v * (T - (t - a.duration i))) =
      (q - 1) * log (a.p i / c i) + (1 - q) * (v * (T - t)) by ring, exp_add]
  ring

theorem positivePower_self {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hq : q < 1) :
    x ≤ positivePower q x := by
  unfold positivePower
  split_ifs with h
  · exact h.le
  · exact Real.self_le_rpow_of_le_one hx hx' hq.le

variable [BorelSpace V] [IsProbabilityMeasure μ] {ι : Type*}

omit [BorelSpace V] in
/-- Stop an induction at the common horizon. The bound includes empty
parts without assigning a contribution to any of them. -/
theorem small_terminal (s : Finset ι) (A : ι → Part X P η) (hq : q < 1) (hv : 0 ≤ v)
    (hs : ∑ j ∈ s, μ.real (A j).piece = 1) (ht : t ≤ T) :
    1 ≤ (∑ j ∈ s, positivePower q (μ.real (A j).piece)) *
      exp ((1 - q) * (v * (T - t))) := by
  have hf : 1 ≤ ∑ j ∈ s, positivePower q (μ.real (A j).piece) := by
    rw [← hs]
    exact Finset.sum_le_sum fun j _ => positivePower_self measureReal_nonneg
      measureReal_le_one hq
  exact one_le_mul_of_one_le_of_one_le hf (Real.one_le_exp_iff.mpr
    (mul_nonneg (sub_nonneg.mpr hq.le) (mul_nonneg hv (sub_nonneg.mpr ht))))

omit [BorelSpace V] [IsProbabilityMeasure μ] in
theorem Block.reverse_step (B : Block μ K X P η T q v ρ)
    (hb : 1 ≤ blockMoment B.family B.costs q v)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (h₀ : 0 ≤ q) (hq : q < 1)
    (s : Finset ι) (A : ι → Part X P η) (ht : T ≤ t) (he : ∀ j ∈ s, (A j).time = t)
    (hnext : ∀ i : B.family.I, 1 ≤
      (∑ j ∈ s, positivePower q (μ.real ((A j).pre B.family i))) *
        exp ((1 - q) * (v * (T - (t - B.family.duration i))))) :
    1 ≤ (∑ j ∈ s, positivePower q (μ.real (A j).piece)) *
      exp ((1 - q) * (v * (T - t))) := by
  calc
    1 ≤ ∑ i, B.factor i := hb
    _ ≤ ∑ i, B.factor i * ((∑ j ∈ s, positivePower q
          (μ.real ((A j).pre B.family i))) *
          exp ((1 - q) * (v * (T - (t - B.family.duration i))))) :=
      Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (B.factor_pos i).le (hnext i)
    _ ≤ _ := by
      simp_rw [Block.factor, childFactor_reverse, Finset.mul_sum]
      rw [← Finset.sum_mul, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply Finset.sum_le_sum
      intro j hj
      exact (A j).charge_reverse hμ B.valid B.positive h₀ hq B.cost_pos
        (B.capacity _ _ _ (A j).near
          (exp_le_exp.mpr (neg_le_neg (ht.trans (he j hj).symm.le))))

end JointCap
