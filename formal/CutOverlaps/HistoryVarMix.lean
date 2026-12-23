import CutOverlaps.HistoryVarListing

/-! Mixed independent codes are used only to transport the deficient
line. Revealing the branch always costs at most the reduction to the
weighted mean of the two conditional entropies. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open scoped NNReal
open Dictionary

section
variable {S : Type*} [MeasurableSpace S] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def left (t : unitInterval) : ℝ≥0 := ⟨1-t.val,sub_nonneg.mpr t.property.2⟩
def right (t : unitInterval) : ℝ≥0 := ⟨t.val,t.property.1⟩

def mix (t : unitInterval) := left t • μ + right t • ν

theorem mix_real (t : unitInterval) (U : Set S) :
    (mix μ ν t).real U = (1-t.val)*μ.real U + t.val*ν.real U := by
  rw [mix,total,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
  rfl

instance mix_prob (t : unitInterval) : IsProbabilityMeasure (mix μ ν t) := by
  constructor
  have e : (mix μ ν t).real univ = 1 := by
    rw [mix_real,probReal_univ,probReal_univ]
    ring
  haveI : IsFiniteMeasure (mix μ ν t) := by unfold mix;infer_instance
  rw [←ofReal_measureReal (μ := mix μ ν t) (s := univ),e,ENNReal.ofReal_one]

theorem mix_start : mix μ ν 0 = μ := by
  ext S _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (mix μ ν 0).real S = μ.real S
  simp [mix_real]

theorem mix_end : mix μ ν 1 = ν := by
  ext S _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (mix μ ν 1).real S = ν.real S
  simp [mix_real]

theorem mix_cont (U : Set S) : Continuous fun t => (mix μ ν t).real U := by
  simp_rw [mix_real]
  fun_prop

theorem mix_pay (t : unitInterval) (R Z : Cells S) :
    (1-t.val)*entropy μ univ R Z + t.val*entropy ν univ R Z ≤
      entropy (mix μ ν t) univ R Z := by
  have h := entropy_lower (left t • μ) (right t • ν) R Z
  rw [entropy_smul,entropy_smul] at h
  exact h

end

variable (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [Nonempty A] in
theorem mix_chi (t : unitInterval) (a : A → ℝ) :
    (iid (mix μ ν t)).chi a = (1-t.val)*(iid μ).chi a + t.val*(iid ν).chi a := by
  simp only [iid_chi,integral_fintype Integrable.of_finite,smul_eq_mul,mix_real,add_mul,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem mix_bound {Y Z : Type*} {t : ℝ} (L : A → Y) (tag : A → Z)
    (ok : Recovers (onQuotient a b ⊥) tag L)
    (pay : ∀ ρ : Measure A, ∀ [IsProbabilityMeasure ρ], ρ = μ ∨ ρ = ν →
      t * (iid ρ).chi a ≤ entropy ρ univ (label L) (label tag))
    (positive : ∀ x, 0 < (iid (mix μ ν x)).chi a) (x : unitInterval) :
    t ≤ (iid (mix μ ν x)).score a b ⊥ := by
  rw [Law.score,finrank_bot,Nat.cast_zero,zero_add,le_div_iff₀ (positive x)]
  refine le_trans ?_ ((mix_pay μ ν x _ _).trans (ok.bound _))
  rw [mix_chi,mul_add,mul_left_comm t,mul_left_comm t]
  exact add_le_add (mul_le_mul_of_nonneg_left (pay μ (.inl rfl)) (left x).property)
    (mul_le_mul_of_nonneg_left (pay ν (.inr rfl)) (right x).property)

end CutOverlaps.History.Sets.Variation
