import ECDigits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A threshold integral equals the entire interaction of distinct inputs -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace ContactLaw


open MeasureTheory

lemma cap_area {a M : ℝ} (ha : 0 ≤ a) (hm : a ≤ M) :
    ∫ x in (0:ℝ)..M, min a x = a*M-a^2/2 := by
  have hc : Continuous (fun x : ℝ ↦ min a x) := continuous_const.min continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) 0 a) (hc.intervalIntegrable a M)]
  have hl : ∫ x in (0:ℝ)..a, min a x = ∫ x in (0:ℝ)..a, x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ha]
    exact fun _ hx ↦ min_eq_right hx.2
  have hu : ∫ x in a..M, min a x = ∫ _x in a..M, a := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hm]
    exact fun _ hx ↦ min_eq_left hx.1
  rw [hl,hu,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

variable {ι : Type*} (a : ι → ℝ)

lemma cap_continuous (s : Finset ι) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, min (a i) x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _x : ℝ ↦ (0:ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (continuous_const.min continuous_id).add ih

lemma area_sum {M : ℝ} (s : Finset ι) (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, a i ≤ M) :
    ∫ x in (0:ℝ)..M, (∑ i ∈ s, min (a i) x) =
    (∑ i ∈ s, a i)*M - (∑ i ∈ s, (a i)^2)/2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    have hc : Continuous (fun x : ℝ ↦ min (a i) x) := continuous_const.min continuous_id
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((cap_continuous a s).intervalIntegrable _ _),ih,cap_area (ha i) (hm i)]
    ring

variable [Fintype ι]

def loss (R : ℝ) := (∑ i, min (a i) R) - min (∑ i, a i) R

theorem vanishes {R : ℝ} (ha : ∀ i, 0 ≤ a i) (hR : ∑ i, a i ≤ R) :
    loss a R = 0 := by
  have hi (i : ι) : a i ≤ R :=
    (Finset.single_le_sum (f:=a) (fun j _ ↦ ha j) (Finset.mem_univ i)).trans hR
  simp [loss,min_eq_left hR,min_eq_left (hi _)]

/-- Twice the entire area is the sum over ordered distinct pairs.
The integrand vanishes at and above the total mass. -/
theorem area (ha : ∀ i, 0 ≤ a i) :
    2 * (∫ x in (0:ℝ)..(∑ i, a i), loss a x) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, a i*a j := by
  let M := ∑ i, a i
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ ha i
  have hi (i : ι) : a i ≤ M :=
    Finset.single_le_sum (f:=a) (fun j _ ↦ ha j) (Finset.mem_univ i)
  have hc : Continuous (fun x : ℝ ↦ min M x) := continuous_const.min continuous_id
  have he : (∑ i, ∑ j ∈ Finset.univ.erase i, a i*a j) =
      M^2 - ∑ i, (a i)^2 := by
    unfold M
    rw [sq,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),sq]
  unfold loss
  rw [intervalIntegral.integral_sub ((cap_continuous a Finset.univ).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),area_sum a Finset.univ ha hi,cap_area hm le_rfl,he]
  unfold M
  ring

end ContactLaw
end
