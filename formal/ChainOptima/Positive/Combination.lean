import ChainOptima.Positive.Dimensions
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Dirac

/-! Signed combinations of a finite list of positive measures.
The coefficient cone is closed and the positive laws are realized
by actual finite measures. On a countable space point masses suffice
to test membership in this real span. -/

noncomputable section
namespace ChainOptima.Positive

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical NNReal

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (B : ι → Measure α)

def integralForm (S : Set α) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ i, p i * (B i).real S
  map_add' p q := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' s p := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

def positiveSpan := {p : ι → ℝ | ∀ S : Set α, 0 ≤ integralForm B S p}

theorem positiveSpan_closed : IsClosed (positiveSpan B) := by
  have he : positiveSpan B = ⋂ S : Set α, {p | 0 ≤ integralForm B S p} := by
    ext p
    simp [positiveSpan]
  rw [he]
  exact isClosed_iInter (fun S =>
    isClosed_le continuous_const (integralForm B S).continuous_of_finiteDimensional)

def plusPart (p : ι → ℝ) := ∑ i, (p i).toNNReal • B i
def realization (p : ι → ℝ) := plusPart B p - plusPart B (-p)

variable [∀ i, IsFiniteMeasure (B i)]

instance plus_finite (p : ι → ℝ) : IsFiniteMeasure (plusPart B p) := by
  unfold plusPart
  infer_instance

instance realization_finite (p : ι → ℝ) : IsFiniteMeasure (realization B p) := by
  unfold realization
  infer_instance

theorem parts (p : ι → ℝ) (S : Set α) :
    integralForm B S p = (plusPart B p).real S - (plusPart B (-p)).real S := by
  rw [plusPart,plusPart,mixture_real,mixture_real,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul,Pi.neg_apply]
  have he : (p i).toNNReal - (((-p i).toNNReal : ℝ≥0) : ℝ) = p i := by
    rcases le_total 0 (p i) with h|h
    · rw [Real.toNNReal_of_nonpos (neg_nonpos.mpr h),Real.coe_toNNReal _ h]
      simp
    rw [Real.toNNReal_of_nonpos h,Real.coe_toNNReal _ (neg_nonneg.mpr h)]
    simp
  rw [he]

theorem realization_eval {p : ι → ℝ} (hp : p ∈ positiveSpan B) (S : Set α) :
    integralForm B S p = (realization B p).real S := by
  have hle : plusPart B (-p) ≤ plusPart B p := by
    intro A
    have hh := hp A
    rw [parts] at hh
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (sub_nonneg.mp hh)
  have he : (realization B p + plusPart B (-p)).real S = (plusPart B p).real S :=
    congrArg (fun μ : Measure α => μ.real S) (Measure.sub_add_cancel_of_le hle)
  rw [measureReal_add_apply] at he
  rw [parts,← he,add_sub_cancel_right]

theorem of_atom_span [Countable α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsFiniteMeasure μ] (h : InAtomSpan B μ) :
    ∃ p ∈ positiveSpan B, realization B p = μ := by
  obtain ⟨p,hp⟩ := h
  have he : μ + plusPart B (-p) = plusPart B p := by
    apply ext_iff_measureReal_singleton.mpr
    intro x
    have hh : μ.real {x} = integralForm B {x} p := hp x
    rw [measureReal_add_apply,hh,parts,sub_add_cancel]
  have hf (S : Set α) : integralForm B S p = μ.real S := by
    rw [parts,← he,measureReal_add_apply,add_sub_cancel_right]
  refine ⟨p,fun S => (hf S).symm ▸ measureReal_nonneg,?_⟩
  rw [realization,← he,Measure.add_sub_cancel]

end ChainOptima.Positive
