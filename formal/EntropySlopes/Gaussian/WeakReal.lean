import EntropySlopes.Gaussian.Convolution
import EntropySlopes.Gaussian.LargeScales

/-!
# The large levels of near-collisions on the real line

No choice of a finite ambient scale interval is needed, even for a
measure of unbounded support. The cube of the threshold and its linear
appearance in the cardinality estimate give the weak one-third exponent.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace EntropySlopes.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {d B : ℕ} {s C δ : ℝ}

open Finset

variable (μ : Measure ℝ) [IsFiniteMeasure μ] {p : ℝ}

def normalized (s : ℝ) (i : ℕ) :=
  (2:ℝ)^(s*i) * ((μ.prod μ).prod (μ.prod μ)).real
    {q | (2:ℝ)^i * |q.1.1+q.1.2-(q.2.1+q.2.2)| ≤ 1}

def exceptional (s C p : ℝ) := {i : ℕ | 5*C*p^3 ≤ normalized μ s i}

theorem real_large_scales (hs : 0 < s) (hu : s < 1) (hC : 0 < C)
    (hf : ∀ x r : ℝ, 0 < r → r ≤ 1 → μ.real (Metric.ball x r) ≤ C * r^s)
    (hp : 0 < p) (T : Finset ℕ) (hT : ↑T ⊆ exceptional μ s C p) :
    min s (1-s) * p * T.card ≤ 888 * μ.real Set.univ * (budget 1 (12+9000))^2 := by
  refine large_scales μ line_data hC (ball_to_fibre hf) (lt_min hs (sub_pos.mpr hu))
    ((min_le_left s (1-s)).trans hu.le) (line_gap hs hu) hp T ?_
    (measurable_pi_lambda _ (fun _ => measurable_id))
  intro i hi
  have h : 5*C*p^3 ≤ normalized μ s i := hT hi
  simpa only [normalized,pow_one,near,real_normDiff,Real.norm_eq_abs] using h

theorem real_weak_third (hs : 0 < s) (hu : s < 1) (hC : 0 < C)
    (hf : ∀ x r : ℝ, 0 < r → r ≤ 1 → μ.real (Metric.ball x r) ≤ C * r^s)
    (hp : 0 < p) :
    (exceptional μ s C p).Finite ∧
      min s (1-s) * p * (exceptional μ s C p).ncard ≤
        888 * μ.real Set.univ * (budget 1 (12+9000))^2 := by
  have he : (exceptional μ s C p).Finite := by
    by_contra h
    have hδ := mul_pos (lt_min hs (sub_pos.mpr hu)) hp
    obtain ⟨n,hn⟩ := exists_nat_gt
      (888 * μ.real Set.univ * (budget 1 (12+9000))^2 / (min s (1-s)*p))
    obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq h n
    have ht := real_large_scales μ hs hu hC hf hp T hT
    rw [hc,mul_comm (min s (1-s)*p)] at ht
    exact (not_lt_of_ge ht) ((div_lt_iff₀ hδ).mp hn)
  refine ⟨he,?_⟩
  have hh := real_large_scales μ hs hu hC hf hp he.toFinset (by simp)
  simpa only [Set.ncard_eq_toFinset_card _ he] using hh

end EntropySlopes.Gaussian
