import VerticalPrediction.Digits
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Orthogonality and finite transfer of joint eigenfunctions

Use the two commuting maps only to separate different pairs of phases.
The finite sums allow arbitrary multiplicity within one eigenspace.
-/

namespace VerticalPrediction

open MeasureTheory ComplexConjugate
noncomputable section

variable {μ : Measure ℝ}

def triple (x : ℝ) := Int.fract (3 * Int.fract x)

def isEigen (μ : Measure ℝ) (T : ℝ → ℝ) (f : ℝ → ℂ) (phaseValue : ℂ) :=
  ∀ᵐ x ∂μ, f (T x) = phaseValue * f x

lemma eigen_cross {T : ℝ → ℝ} {f g : ℝ → ℂ} {z w : ℂ}
    (h : MeasurePreserving T μ μ) (hf : Measurable f) (hg : Measurable g)
    (ef : isEigen μ T f z) (eg : isEigen μ T g w)
    (hw : ‖w‖ = 1) (hne : z ≠ w) :
    (∫ x, f x * conj (g x) ∂μ) = 0 := by
  have hm : Measurable (fun x => f x * conj (g x)) :=
    hf.mul (Complex.continuous_conj.measurable.comp hg)
  have hi : (∫ x, f x * conj (g x) ∂μ) =
      (z * conj w) * ∫ x, f x * conj (g x) ∂μ := by
    have hh := integral_map (μ := μ) h.measurable.aemeasurable
      (hm.aestronglyMeasurable (μ := Measure.map T μ))
    rw [h.map_eq] at hh
    refine hh.trans ?_
    refine Eq.trans ?_ (integral_const_mul (μ := μ) (z * conj w) (fun x => f x * conj (g x)))
    refine integral_congr_ae ?_
    filter_upwards [ef,eg] with x hx hy
    rw [hx, hy, map_mul]
    ring
  have ht : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  by_contra hn
  have he := mul_right_cancel₀ hn ((one_mul _).trans hi)
  apply hne
  calc
    z = z * (w * conj w) := by rw [ht,mul_one]
    _ = (z * conj w) * w := by ring
    _ = w := by rw [← he, one_mul]

structure Waves (μ : Measure ℝ) (m : ℕ) where
  preserves₂ : MeasurePreserving (shift 1) μ μ
  preserves₃ : MeasurePreserving triple μ μ
  freq₂ : Fin m → ℂ
  freq₃ : Fin m → ℂ
  unit₂ : ∀ i, ‖freq₂ i‖ = 1
  unit₃ : ∀ i, ‖freq₃ i‖ = 1
  distinct : Function.Injective (fun i => (freq₂ i,freq₃ i))
  entry : Fin m → ℝ → ℂ
  meas : ∀ i, Measurable (entry i)
  square : ∀ i, Integrable (fun x => ‖entry i x‖^2) μ
  eig₂ : ∀ i, isEigen μ (shift 1) (entry i) (freq₂ i)
  eig₃ : ∀ i, isEigen μ triple (entry i) (freq₃ i)

namespace Waves

variable {m : ℕ} (a : Waves μ m)

def mass (i : Fin m) := ∫ x, ‖a.entry i x‖^2 ∂μ

lemma mass_nonneg (i : Fin m) : 0 ≤ a.mass i := integral_nonneg fun _ => sq_nonneg _

lemma cross {i j : Fin m} (h : i ≠ j) :
    (∫ x, a.entry i x * conj (a.entry j x) ∂μ) = 0 := by
  by_cases hh : a.freq₂ i = a.freq₂ j
  · have hd : a.freq₃ i ≠ a.freq₃ j := fun he => h (a.distinct (Prod.ext hh he))
    exact eigen_cross a.preserves₃ (a.meas _) (a.meas _) (a.eig₃ _) (a.eig₃ _) (a.unit₃ _) hd
  · exact eigen_cross a.preserves₂ (a.meas _) (a.meas _) (a.eig₂ _) (a.eig₂ _) (a.unit₂ _) hh

lemma pair_int (i j : Fin m) :
    Integrable (fun x => a.entry i x * conj (a.entry j x)) μ := by
  have hm := (a.meas i).mul (Complex.continuous_conj.measurable.comp (a.meas j))
  refine ((a.square i).add (a.square j)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [norm_mul, Complex.norm_conj, Pi.add_apply]
  nlinarith [sq_nonneg (‖a.entry i x‖ - ‖a.entry j x‖)]

def combine (v : Fin m → ℂ) (x : ℝ) := ∑ i, v i * a.entry i x

def term (v : Fin m → ℂ) (i j : Fin m) (x : ℝ) :=
  (v i * conj (v j)) * (a.entry i x * conj (a.entry j x))

lemma term_int (v : Fin m → ℂ) (i j : Fin m) : Integrable (a.term v i j) μ :=
  (a.pair_int i j).const_mul _

lemma expansion (v : Fin m → ℂ) (x : ℝ) :
    ((‖a.combine v x‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, a.term v i j x := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [combine, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold term
  ring

lemma expansion_int (v : Fin m → ℂ) :
    Integrable (fun x => ‖a.combine v x‖ ^ 2) μ := by
  have hi : Integrable (fun x => ∑ i, ∑ j, a.term v i j x) μ :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => a.term_int v i j
  simp_rw [← a.expansion v] at hi
  exact hi.re

lemma energy_sum (v : Fin m → ℂ) :
    (∫ x, ‖a.combine v x‖^2 ∂μ) = ∑ i, ‖v i‖^2 * a.mass i := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [a.expansion v]
  rw [integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => a.term_int v i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => a.term_int v i j),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [term, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    refine Eq.trans (integral_const_mul (μ := μ) ((‖v i‖^2 : ℝ) : ℂ)
      (fun x => ((‖a.entry i x‖^2 : ℝ) : ℂ))) ?_
    rw [Complex.ofReal_mul]
    exact congrArg (fun w : ℂ => ((‖v i‖^2 : ℝ) : ℂ)*w)
      (integral_complex_ofReal (μ := μ) (f := fun x => ‖a.entry i x‖^2))
  · intro j _ hne
    simp only [term]
    refine Eq.trans (integral_const_mul (μ := μ) (v i * conj (v j))
      (fun x => a.entry i x * conj (a.entry j x))) ?_
    exact (congrArg (fun w : ℂ => (v i * conj (v j)) * w)
      (a.cross (Ne.symm hne))).trans (mul_zero _)

end Waves
end
end VerticalPrediction
