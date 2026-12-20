import TwoStrips.CircleAtoms
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Choosing the independent factors from the actual energy infimum

The admissible set is nonempty by normalized Haar measure.
In particular a vanishing real infimum cannot come from an empty set.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace TwoStrips.Critical

abbrev C := AddCircle (1 : ℝ)

def invariant (P : ℕ) (ν : Measure C) : Prop :=
  ν.map (fun z => P • z) = ν ∧ ν.map (fun z => (2*P+1) • z) = ν

def admissible (P : ℕ) (ν : Measure C) : Prop :=
  invariant P ν ∧ ν {z : C | (P+1) • z = 0} = 0

def energies (P : ℕ) : Set ℝ :=
  {e | ∃ ν : ProbabilityMeasure C, admissible P ν ∧ e = ∫ z : C, ‖z‖^2 ∂(ν : Measure C)}

def firstMoment (ν : Measure C) := ∫ z : C, ‖z‖ ∂ν

lemma firstMoment_nonneg (ν : Measure C) : 0 ≤ firstMoment ν :=
  integral_nonneg (fun _ => norm_nonneg _)

lemma volume_atomless : NoAtoms (volume : Measure C) := by
  constructor
  intro z
  rw [← Metric.closedBall_zero,AddCircle.volume_closedBall]
  norm_num

lemma volume_invariant {k : ℕ} (hk : 0 < k) :
    (volume : Measure C).map (fun z => k • z) = volume := by
  have hz : (k : ℤ) ≠ 0 := by omega
  simpa only [natCast_zsmul] using
    ((volume : Measure C).measurePreserving_zsmul hz).map_eq

lemma energies_nonempty (P : ℕ) (hP : 2 ≤ P) : (energies P).Nonempty := by
  letI : NoAtoms (volume : Measure C) := volume_atomless
  letI : IsProbabilityMeasure (volume : Measure C) :=
    ⟨by rw [AddCircle.measure_univ]; norm_num⟩
  refine ⟨_,⟨volume,inferInstance⟩,⟨⟨volume_invariant (by omega),volume_invariant
    (by omega)⟩,?_⟩,rfl⟩
  exact (AddCircle.finite_torsion (1:ℝ) (Nat.succ_pos P)).measure_zero volume

lemma small_factor (P : ℕ) (hP : 2 ≤ P) (zero : sInf (energies P) = 0)
    {t : ℝ} (ht : 0 < t) :
    ∃ ν : ProbabilityMeasure C, admissible P ν ∧ firstMoment ν ≤ t := by
  have low : sInf (energies P) < t^2 := by rw [zero]; positivity
  obtain ⟨e,⟨ν,hν,rfl⟩,he⟩ := exists_lt_of_csInf_lt (energies_nonempty P hP) low
  refine ⟨ν,hν,?_⟩
  have bound := (CircleAtoms.sq_integral_norm_le (ν : Measure C)).trans_lt he
  unfold firstMoment
  nlinarith

lemma choose_factors (P : ℕ) (hP : 2 ≤ P) (zero : sInf (energies P) = 0)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ ν : ℕ → ProbabilityMeasure C, (∀ j, admissible P (ν j)) ∧
      Summable (fun j => firstMoment (ν j)) ∧ (∑' j, firstMoment (ν j)) ≤ ε := by
  let b := fun i : ℕ => (ε/2)*(1/2:ℝ)^i
  have hsum : HasSum b ε := by
    have hg := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (ε/2)
    rwa [show ε/2*(1-1/2:ℝ)⁻¹ = ε by ring] at hg
  choose ν good upper using fun i => small_factor P hP zero (show 0 < b i by dsimp [b]; positivity)
  have hs := Summable.of_nonneg_of_le (fun i => firstMoment_nonneg (ν i)) upper hsum.summable
  exact ⟨ν,good,hs,(hs.tsum_le_tsum upper hsum.summable).trans_eq hsum.tsum_eq⟩

end TwoStrips.Critical
