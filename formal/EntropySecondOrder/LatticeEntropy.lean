import EntropySecondOrder.Lattice

/-!
# A one-sided bound for the entropy of the lattice Gaussian

A wider Gaussian gives a summable upper bound for the information
charge. Its integral is expressed by two partition functions.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

def baseEntropy (s : ℝ) := ∑' k, lattice s k * (-log (lattice s k))
def tilt (u : ℝ) := u*(2+u)/(1+u)^2
def charge (s u : ℝ) (k : ℤ) :=
  lattice s k * log (partition s) +
    (kernel ((1+u)*s) k / partition s - lattice s k) / tilt u

variable {s u : ℝ}
theorem tilt_pos (hu : 0 < u) : 0 < tilt u := by unfold tilt; positivity

theorem log_lattice (hs : 0 < s) (k : ℤ) :
    -log (lattice s k) = log (partition s) + beta s * (k:ℝ)^2 := by
  rw [lattice,kernel,log_div (exp_pos _).ne' (partition_pos hs).ne',log_exp]
  ring

theorem charge_nonneg (hs : 0 < s) (k : ℤ) : 0 ≤ lattice s k * (-log (lattice s k)) := by
  have hk := lattice_pos hs k
  have hh : lattice s k ≤ 1 :=
    (le_hasSum (lattice_total hs) k (fun i _ => (lattice_pos hs i).le))
  exact mul_nonneg hk.le (neg_nonneg.mpr (log_nonpos hk.le hh))

theorem charge_le (hs : 0 < s) (hu : 0 < u) (k : ℤ) :
    lattice s k * (-log (lattice s k)) ≤ charge s u k := by
  have hp := tilt_pos hu
  have h₀ := partition_pos hs
  have h : kernel s k * (tilt u * beta s * (k:ℝ)^2 + 1) ≤ kernel ((1+u)*s) k := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq
    rw [kernel,← exp_add]
    congr 1
    unfold tilt beta
    field_simp
    ring
  rw [log_lattice hs,charge,mul_add,add_le_add_iff_left,le_div_iff₀ hp]
  unfold lattice
  field_simp
  linarith only [h]

theorem charge_sum (hs : 0 < s) (hu : 0 < u) : HasSum (charge s u)
    (log (partition s) + (partition ((1+u)*s) / partition s - 1)/tilt u) := by
  have hg := (kernel_summable (show 0 < (1+u)*s by positivity)).hasSum
  have hk := lattice_total hs
  simpa only [one_mul,partition,charge] using (hk.mul_right (log (partition s))).add
    (((hg.div_const (partition s)).sub hk).div_const (tilt u))

theorem lattice_finite (hs : 0 < s) : Summable (fun k => lattice s k * (-log (lattice s k))) :=
  Summable.of_nonneg_of_le (charge_nonneg hs) (charge_le hs one_pos) (charge_sum hs one_pos).summable

theorem base_upper (hs : 0 < s) (hu : 0 < u) :
    baseEntropy s ≤ log (partition s) + (partition ((1+u)*s) / partition s - 1) / tilt u :=
  hasSum_le (charge_le hs hu) (lattice_finite hs).hasSum (charge_sum hs hu)

end EntropySecondOrder.Example
