import CutOverlaps.ClockPacketBand
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open ProbabilityTheory

variable {K : Set unitInterval} (q : Source K) (r : q.A → ℝ)

def part (j : ℕ) (x : Path q.A) := r (x j)
def total (l : ℕ) (x : Path q.A) := ∑ j ∈ Finset.range l, part q r j x
def mean := ∫ a, r a ∂q.ν

theorem part_meas (j : ℕ) : Measurable (part q r j) :=
  (measurable_of_finite r).comp (measurable_pi_apply (j:ℤ))

theorem total_meas (l : ℕ) : Measurable (total q r l) :=
  Finset.measurable_sum _ (fun j _ => part_meas q r j)

theorem part_mean (j : ℕ) : (∫ x, part q r j x ∂q.paths) = mean q r := by
  have map : q.paths.map (fun x => x (j:ℤ)) = q.ν :=
    Measure.infinitePi_map_eval (fun _ : ℤ => q.ν) j
  unfold mean
  conv => rhs; rw [←map]
  exact (integral_map (μ := q.paths) (measurable_pi_apply (j:ℤ)).aemeasurable
    (measurable_of_finite r).aestronglyMeasurable).symm

theorem part_indep {i j : ℕ} (ne : i ≠ j) : IndepFun (part q r i) (part q r j) q.paths := by
  have h : iIndepFun (fun (k : ℤ) (x : Path q.A) => r (x k)) q.paths :=
    iIndepFun_infinitePi (P := fun _ : ℤ => q.ν) (X := fun _ => r)
      (fun _ => measurable_of_finite _)
  exact h.indepFun (show (i:ℤ) ≠ j by exact_mod_cast ne)

variable {q r} {R : ℝ} (cap : ∀ a, r a ∈ Icc 0 R)
include cap

theorem part_mem (j : ℕ) : MemLp (part q r j) 2 q.paths := by
  refine MemLp.of_bound (part_meas q r j).aestronglyMeasurable R ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,part,abs_of_nonneg (cap _).1]
  exact (cap _).2

theorem total_mean (l : ℕ) : (∫ x, total q r l x ∂q.paths) = l * mean q r := by
  have h := integral_finset_sum (Finset.range l)
    (fun j _ => (part_mem cap j).integrable (by norm_num))
  simpa only [total,part_mean,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h

theorem total_variance (l : ℕ) :
    variance (total q r l) q.paths ≤ l * R^2 := by
  have sum : total q r l = ∑ i ∈ Finset.range l, part q r i := by
    ext x
    simp [total]
  rw [sum,IndepFun.variance_sum (fun i _ => part_mem cap i)
    (fun _ _ _ _ ne => part_indep q r ne)]
  have each (i : ℕ) : variance (part q r i) q.paths ≤ R^2 := by
    have interval : ∀ᵐ x ∂q.paths, part q r i x ∈ Icc 0 R := ae_of_all _ fun _ => cap _
    refine (variance_le_sq_of_bounded interval (part_meas q r i).aemeasurable).trans ?_
    nlinarith [sq_nonneg R]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range l) (fun i _ => each i))

theorem concentration {l : ℕ} {d β : ℝ} (pos : 0 < d) (rare : l*R^2 ≤ β*d^2) :
    q.paths.real {x | d ≤ |total q r l x - l * mean q r|} ≤ β := by
  have h := meas_ge_le_variance_div_sq
    (memLp_finset_sum (Finset.range l) (fun i _ => part_mem cap i)) pos
  change q.paths {x | d ≤ |total q r l x - ∫ y, total q r l y ∂q.paths|} ≤
    ENNReal.ofReal (variance (total q r l) q.paths / d^2) at h
  rw [total_mean cap] at h
  have v := variance_nonneg (total q r l) q.paths
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg v (sq_nonneg _))]
  exact (div_le_iff₀ (by positivity)).mpr ((total_variance cap l).trans rare)

end DistinctPressure.PacketGain.Clock
