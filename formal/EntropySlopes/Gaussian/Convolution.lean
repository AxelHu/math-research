import EntropySlopes.Gaussian.Unbounded

/-!
# The exact energy endpoint for a real self-convolution

Only a finite Borel measure and an upper mass bound on small open
balls are required. The measure need not have compact support or
total mass one. The kernel takes the value infinity on the diagonal.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace EntropySlopes.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {d B : ℕ} {s C δ : ℝ}

def realVector (x : ℝ) (_i : Fin 1) := x

theorem in_dyadic_ball (n : ℕ) (x : ℝ) (z : Fin 1 → ℤ)
    (hz : dyad realVector n x = z) :
    x ∈ Metric.ball ((z 0 : ℝ) / 2^n) ((2:ℝ)^n)⁻¹ := by
  have hn : 0 < (2:ℝ)^n := by positivity
  have he : ⌊2^n * x⌋ = z 0 := congrFun hz 0
  have h₁ := Int.floor_le (2^n * x)
  have h₂ := Int.lt_floor_add_one (2^n * x)
  rw [he] at h₁ h₂
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by linarith)))]
  rw [← one_div,sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hn]
  linarith

theorem ball_to_fibre {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hf : ∀ x r : ℝ, 0 < r → r ≤ 1 → μ.real (Metric.ball x r) ≤ C * r^s) :
    DyadicBound realVector μ s C := by
  intro n z
  have hh : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hr : ((2:ℝ)^n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
  refine (measureReal_mono (fun x hx => in_dyadic_ball n x z hx)
    (measure_ne_top μ _)).trans ?_
  have h := hf ((z 0 : ℝ)/2^n) (((2:ℝ)^n)⁻¹) (by positivity) hr
  rwa [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),
    mul_comm (n:ℝ) s,← Real.rpow_neg (by norm_num)] at h

theorem real_normDiff (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    normDiff realVector p = ‖p.1.1+p.1.2-(p.2.1+p.2.2)‖ := by
  exact pi_norm_const (ι := Fin 1) _

theorem real_energy_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : 0 < s) (hu : s < 1) (hC : 0 < C)
    (hf : ∀ x r : ℝ, 0 < r → r ≤ 1 → μ.real (Metric.ball x r) ≤ C * r^s) :
    rieszEnergy s (μ ∗ μ) ≤
      ((μ.prod μ).prod (μ.prod μ)) Set.univ +
      ENNReal.ofReal (ceiling 1 12 s C (min s (1-s)) (μ.real Set.univ)) := by
  have hm : Measurable realVector := measurable_pi_lambda _ (fun _ => measurable_id)
  have h := normDiff_bound hm μ line_data hs hC (ball_to_fibre hf)
    (lt_min hs (sub_pos.mpr hu)) ((min_le_left s (1-s)).trans hu.le) (line_gap hs hu)
  rw [rieszEnergy_self]
  simpa only [real_normDiff] using h

/-- The one-dimensional endpoint with a genuine convolution and no analytic input. -/
theorem real_self_convolution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : 0 < s) (hu : s < 1) (hC : 0 < C)
    (hf : ∀ x r : ℝ, 0 < r → r ≤ 1 → μ.real (Metric.ball x r) ≤ C * r^s) :
    (∫⁻ p, ENNReal.ofReal ‖p.1 - p.2‖ ^ (-s) ∂(μ ∗ μ).prod (μ ∗ μ)) < ⊤ :=
  lt_of_le_of_lt (real_energy_bound μ hs hu hC hf)
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩)

end EntropySlopes.Gaussian
