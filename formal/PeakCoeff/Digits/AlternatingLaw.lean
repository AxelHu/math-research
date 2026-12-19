import PeakCoeff.Digits.CircleLaw

/-! Invariance determines the two weights. Normalization and invariance
of the proposed maximizer are both verified. -/

noncomputable section
namespace PeakDigits
open Set MeasureTheory Measure Filter
open scoped ENNReal

def alternating (s : ℕ) : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • (dirac (contact s) + dirac (-contact s))

instance alternating_probability (s : ℕ) : IsProbabilityMeasure (alternating s) := by
  constructor
  rw [alternating,smul_apply,add_apply,measure_univ,measure_univ,one_add_one_eq_two,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem alternating_support (s : ℕ) : ∀ᵐ x ∂alternating s, |x|=contact s := by
  apply ae_smul_measure
  rw [ae_add_measure_iff,ae_dirac_eq,ae_dirac_eq]
  simp [abs_of_pos (contact_pos s)]

variable {s : ℕ} (hs : 3≤s)
include hs

theorem map_pair (a b : ℝ≥0∞) :
    (a • dirac (contact s) + b • dirac (-contact s)).map (circleMap s) =
      a • dirac (-contact s) + b • dirac (contact s) := by
  rw [Measure.map_add _ _ (circle_measurable s),Measure.map_smul,Measure.map_smul,map_dirac,map_dirac,
    circle_flip hs (abs_of_pos (contact_pos s)),
    circle_flip hs (by rw [abs_neg,abs_of_pos (contact_pos s)]),neg_neg]

theorem alternating_invariant : MeasurePreserving (circleMap s) (alternating s) (alternating s) := by
  refine ⟨circle_measurable _,?_⟩
  rw [alternating,smul_add,map_pair hs,add_comm]

theorem alternating_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : MeasurePreserving (circleMap s) μ μ) (hh : ∀ᵐ z ∂μ, |z|=contact s) :
    μ=alternating s := by
  let a := contact s
  have ha : 0<a := contact_pos s
  have hd : Disjoint ({a}:Set ℝ) {-a} := Set.disjoint_singleton.mpr (by linarith)
  have hc : ∀ᵐ z ∂μ, z∈({a}:Set ℝ) ∪ {-a} := by
    filter_upwards [hh] with z hz
    exact (abs_eq ha.le).mp hz
  have hi := (restrict_eq_self_of_ae_mem hc).symm
  rw [restrict_union hd (measurableSet_singleton _),restrict_singleton,restrict_singleton] at hi
  have hm : μ {a} + μ {-a} = 1 := by
    have ht := congrArg (fun ν : Measure ℝ => ν univ) hi
    simpa only [add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one] using ht.symm
  have hj : μ = μ {a} • dirac (-a) + μ {-a} • dirac a := by
    calc
      μ = μ.map (circleMap s) := h.map_eq.symm
      _ = _ := (congrArg (Measure.map (circleMap s)) hi).trans (map_pair hs _ _)
  have ht : (2:ℝ≥0∞) • μ = dirac a + dirac (-a) := by
    calc
      (2:ℝ≥0∞) • μ = μ + μ := by rw [←one_add_one_eq_two,add_smul,one_smul]
      _ = (μ {a} • dirac a + μ {-a} • dirac (-a)) +
          (μ {a} • dirac (-a) + μ {-a} • dirac a) := congrArg₂ (·+·) hi hj
      _ = (μ {a} + μ {-a}) • (dirac a + dirac (-a)) := by
        rw [add_smul,smul_add,smul_add]
        rw [add_add_add_comm,add_comm (μ {-a} • dirac (-a))]
      _ = _ := by rw [hm,one_smul]
  unfold alternating
  change μ=(2:ℝ≥0∞)⁻¹ • (dirac a + dirac (-a))
  rw [←ht,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]

end PeakDigits
