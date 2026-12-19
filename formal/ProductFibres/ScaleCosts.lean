import ProductFibres.TwoScale
import ProductFibres.CompactFrames

/-! One-scale estimates in a uniform family, with constants chosen
before the projection and centre. We may pay a constant enlargement
of the ball without changing the exponent. -/
noncomputable section
namespace ProductFibres.Splice
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

theorem retention (a b : ℝ≥0∞) : 1 - (a+b) ≤ (1-a)*(1-b) := by
  rw [← tsub_tsub,tsub_le_iff_right]
  calc
    _ = (1-a)*1 := (mul_one _).symm
    _ ≤ (1-a)*(1-b+b) := mul_le_mul_right le_tsub_add _
    _ = (1-a)*(1-b)+(1-a)*b := mul_add _ _ _
    _ ≤ _ := add_le_add_right (by simpa using (mul_le_mul_left (tsub_le_self (a:=(1:ℝ≥0∞)) (b:=a)) b)) _

theorem retention_power {t A B a b : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hA : 0 < A) (hB : 0 < B) :
    1 - ENNReal.ofReal ((A+B)*t^(min a b)) ≤
      (1-ENNReal.ofReal (A*t^a))*(1-ENNReal.ofReal (B*t^b)) := by
  refine le_trans (tsub_le_tsub_left ?_ _) (retention _ _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht' (min_le_left ..)) hA.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht' (min_le_right ..)) hB.le)

theorem product_power {t A B : ℝ} (ht : 0 < t) (hA : 0 < A) (v u : ℝ) :
    ENNReal.ofReal (A*t^v) * ENNReal.ofReal (B*t^u) =
      ENNReal.ofReal (A*B*t^(u+v)) := by
  rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_add ht]
  congr 1
  ring

variable {E : Type*} [MeasurableSpace E] {Y : Type*} [MetricSpace Y]


def single (μ : Measure E) (P : E → Y) (r : ℝ) (a A : ℝ≥0∞) : Prop :=
  ∃ ν : Measure E, ν ≤ μ ∧ 1-a ≤ ν univ ∧ ∀ y, ν (P ⁻¹' closedBall y r) ≤ A

section Linear
variable {X : Type*} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def uniform (μ : Measure X) (S : Set (X →L[ℝ] Z)) (u : ℝ) : Prop :=
  ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ P ∈ S,
    single μ P t (ENNReal.ofReal (A*t^a)) (ENNReal.ofReal (A*t^u))

theorem enlarge {μ : Measure X} {S : Set (X →L[ℝ] Z)} {u : ℝ}
    (h : uniform μ S u) {D : ℝ} (hD : 0 < D) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ P ∈ S,
      single μ P (D*t) (ENNReal.ofReal (A*t^a)) (ENNReal.ofReal (A*t^u)) := by
  obtain ⟨B,a,hB,ha,hh⟩ := h
  refine ⟨B * max (D^a) (D^u),a,by positivity,ha,?_⟩
  have ht : Tendsto (fun t => D*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul D
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hD ht
  filter_upwards [ht.eventually hh,self_mem_nhdsWithin] with t h1 ht
  change 0 < t at ht
  intro P hP
  obtain ⟨ν,hν,hq,hcap⟩ := h1 P hP
  refine ⟨ν,hν,le_trans (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal ?_) _) hq,
    fun y => (hcap y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [Real.mul_rpow hD.le ht.le,← mul_assoc]
    gcongr
    exact le_max_left ..
  · rw [Real.mul_rpow hD.le ht.le,← mul_assoc]
    gcongr
    exact le_max_right ..

end Linear
end ProductFibres.Splice
