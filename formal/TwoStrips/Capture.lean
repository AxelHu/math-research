import TwoStrips.RationalArcs
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Summing the terminal labels for an arbitrary invariant measure

Only invariance on periodic open subsets of the real line is used.
-/

open MeasureTheory
open scoped ENNReal

namespace TwoStrips
noncomputable section

def preScale (u : ℕ) (s : Set ℝ) : Set ℝ := (fun x : ℝ => u*x) ⁻¹' s

def PreservesArcs (μ : Measure ℝ) (u : ℕ) : Prop :=
  ∀ s : Set ℝ, IsOpen s → PeriodicSet s → μ (preScale u s) = μ s

variable {P Q N d a D : ℕ} {μ : Measure ℝ} {s : Set ℝ} {ε ρ : ℝ}

theorem preScale_open (hs : IsOpen s) (u : ℕ) : IsOpen (preScale u s) :=
  hs.preimage (continuous_const.mul continuous_id)

theorem preScale_periodic (hs : PeriodicSet s) (u : ℕ) : PeriodicSet (preScale u s) := by
  intro x hx n
  change (u : ℝ)*(x+n) ∈ s
  rw [mul_add]
  simpa using hs _ hx ((u : ℤ)*n)

theorem PreservesArcs.mul (hP : PreservesArcs μ P) (hQ : PreservesArcs μ Q) :
    PreservesArcs μ (P*Q) := by
  intro s ho hs
  have he : preScale (P*Q) s = preScale Q (preScale P s) := by
    ext x
    simp [preScale, mul_assoc]
  rw [he, hQ _ (preScale_open ho _) (preScale_periodic hs _), hP s ho hs]

theorem PreservesArcs.pow (hP : PreservesArcs μ P) (n : ℕ) :
    PreservesArcs μ (P^n) := by
  induction n with
  | zero =>
    intro s _ _
    simp [preScale]
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hP

theorem iterate_le (hP : P ≤ Q) (hQ : 1 ≤ Q) {ij : ℕ × ℕ} (hij : ij.1+ij.2 ≤ N) :
    iteratePair P Q ij ≤ Q^N := by
  unfold iteratePair
  apply le_trans _ (Nat.pow_le_pow_right hQ hij)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP _)

theorem single_capture (ha : 2 ≤ a) (hd : Admissible P a d) (hdd : d ≤ D)
    (hρ : ((a*P+1 : ℕ) : ℝ)^budget a D * ε ≤ ρ) :
    ∃ B : Finset (ℕ × ℕ), B.card ≤ budget a D ∧
      rationalArcs d 0 ε ⊆ ⋃ ij ∈ B,
        preScale (iteratePair P (a*P+1) ij) (rationalArcs d (1/((a : ℝ)+2)) ρ) := by
  obtain ⟨B,hcard,ht,he⟩ := escape_times ha hd hdd
  refine ⟨B,hcard,?_⟩
  rintro x ⟨y,hy,_,hxy⟩
  obtain ⟨ij,hij,hh⟩ := he y hy
  refine Set.mem_iUnion₂.mpr ⟨ij,hij,?_⟩
  let u := iteratePair P (a*P+1) ij
  have hcop : d.Coprime u :=
    (hd.2.1.pow_right _).mul_right (hd.2.2.1.pow_right _)
  refine ⟨(u : ℝ)*y,hy.multiply hcop,hh,?_⟩
  have hPQ : P ≤ a*P+1 := by nlinarith
  have hu := iterate_le hPQ (by omega) (ht ij hij)
  have hQ : 0 < ((a*P+1 : ℕ) : ℝ)^budget a D := by positivity
  have hu' : (u : ℝ) ≤ ((a*P+1 : ℕ) : ℝ)^budget a D := by exact_mod_cast hu
  change |(u : ℝ)*x-u*y| < ρ
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu' (abs_nonneg _))
    (lt_of_lt_of_le (mul_lt_mul_of_pos_left hxy hQ) hρ)

theorem single_measure (ha : 2 ≤ a) (hd : Admissible P a d) (hdd : d ≤ D)
    (hP : PreservesArcs μ P) (hQ : PreservesArcs μ (a*P+1))
    (hρ : ((a*P+1 : ℕ) : ℝ)^budget a D * ε ≤ ρ) :
    μ (rationalArcs d 0 ε) ≤
      budget a D * μ (rationalArcs d (1/((a : ℝ)+2)) ρ) := by
  obtain ⟨B,hcard,hc⟩ := single_capture ha hd hdd hρ
  refine (measure_mono hc).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have he : ∀ ij : ℕ × ℕ,
      μ (preScale (iteratePair P (a*P+1) ij) (rationalArcs d (1/((a : ℝ)+2)) ρ)) =
        μ (rationalArcs d (1/((a : ℝ)+2)) ρ) := by
    intro ij
    exact ((hP.pow ij.1).mul (hQ.pow ij.2)) _ (rationalArcs_open _ _ _) (rationalArcs_periodic _ _ _)
  simp only [he, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast hcard) _

/-- A tail bound valid even for measures with no rational atoms.
The expansion radius is controlled by the full two-strip area. -/
theorem neighborhood_measure (ha : 2 ≤ a) {I : Finset ℕ}
    (hd : ∀ d ∈ I, Admissible P a d ∧ d ≤ D)
    (hP : PreservesArcs μ P) (hQ : PreservesArcs μ (a*P+1))
    (hρ : ((a*P+1 : ℕ) : ℝ)^budget a D * ε ≤ ρ)
    (hsmall : ρ ≤ 1/((a : ℝ)+2)/2) (hsep : 2*ρ*(D : ℝ)^2 ≤ 1) :
    μ (⋃ d ∈ I, rationalArcs d 0 ε) ≤
      budget a D * μ {x | 1/((a : ℝ)+2)/2 ≤ |centered x|} := by
  let α := 1/((a : ℝ)+2)
  have hI : ∀ d ∈ I, 0 < d ∧ d ≤ D := by
    intro d hi
    obtain ⟨⟨h₂,_⟩,hD⟩ := hd d hi
    exact ⟨by omega,hD⟩
  have he := measure_biUnion_finset (μ := μ) (arcs_disjoint hI hsep α)
    (fun d _ => (rationalArcs_open _ _ _).measurableSet)
  calc
    _ ≤ ∑ d ∈ I, μ (rationalArcs d 0 ε) := measure_biUnion_finset_le _ _
    _ ≤ ∑ d ∈ I, budget a D * μ (rationalArcs d α ρ) :=
      Finset.sum_le_sum (fun d hi => single_measure ha (hd d hi).1 (hd d hi).2 hP hQ hρ)
    _ = budget a D * μ (⋃ d ∈ I, rationalArcs d α ρ) := by rw [he, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply measure_mono
      intro x hx
      obtain ⟨d,_,hxd⟩ := Set.mem_iUnion₂.mp hx
      exact rationalArcs_tail d hsmall hxd

theorem measurable_tail (α : ℝ) : MeasurableSet {x | α ≤ |centered x|} := by
  apply IsClosed.measurableSet
  rw [← isOpen_compl_iff]
  simp only [Set.compl_setOf, not_le]
  apply Metric.isOpen_iff.mpr
  intro x hx
  change |centered x| < α at hx
  refine ⟨α-|centered x|, sub_pos.mpr hx, ?_⟩
  intro y hy
  have hh : |x-y| < α-|centered x| := by
    rw [abs_sub_comm]
    simpa only [Metric.mem_ball, Real.dist_eq] using hy
  change |centered y| < α
  linarith [centered_continuity_bound x y]

theorem measure_tail (μ : Measure ℝ) (a : ℕ) :
    μ {x | 1/((a : ℝ)+2)/2 ≤ |centered x|} ≤
      ENNReal.ofReal (4*((a : ℝ)+2)^2) * ∫⁻ x, ENNReal.ofReal (sqDist x) ∂μ := by
  let t := 1/((a : ℝ)+2)/2
  let s := {x | t ≤ |centered x|}
  have he : μ s = ∫⁻ x, s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
    rw [lintegral_indicator (measurable_tail t), lintegral_const]
    simp [s]
  change μ s ≤ _
  rw [he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (by positivity)]
    have hsq := pow_le_pow_left₀ (by unfold t; positivity : 0 ≤ t) (show t ≤ |centered x| from hx) 2
    rw [sq_abs] at hsq
    have hlo := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4*((a : ℝ)+2)^2)
    have hid : 4*((a : ℝ)+2)^2*t^2 = 1 := by unfold t; field_simp; ring
    rw [hid] at hlo
    simpa only [sqDist, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlo
  · rw [Set.indicator_of_notMem hx]
    exact zero_le _

theorem neighborhood_energy (ha : 2 ≤ a) {I : Finset ℕ}
    (hd : ∀ d ∈ I, Admissible P a d ∧ d ≤ D)
    (hP : PreservesArcs μ P) (hQ : PreservesArcs μ (a*P+1))
    (hρ : ((a*P+1 : ℕ) : ℝ)^budget a D * ε ≤ ρ)
    (hsmall : ρ ≤ 1/((a : ℝ)+2)/2) (hsep : 2*ρ*(D : ℝ)^2 ≤ 1) :
    μ (⋃ d ∈ I, rationalArcs d 0 ε) ≤
      budget a D * (ENNReal.ofReal (4*((a : ℝ)+2)^2) *
        ∫⁻ x, ENNReal.ofReal (sqDist x) ∂μ) :=
  (neighborhood_measure ha hd hP hQ hρ hsmall hsep).trans (mul_le_mul_right (measure_tail μ a) _)

end
end TwoStrips
