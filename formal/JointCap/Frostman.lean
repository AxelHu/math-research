import JointCap.TestBound
import JointCap.ReverseDensity
import JointCap.Strong

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

/-- One density, strictly positive off a null set, with a negative moment
and a bound for all centers, radii, observations and nearby readouts. -/
def CommonDensity (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V) (δ q v C : ℝ) : Prop :=
  ∃ f : Test V, (∀ᵐ x ∂μ, 0 < f.val x) ∧
    Integrable (fun x => f.val x ^ (1 - q)) μ ∧
    ∀ P ∈ K, ∀ (F : V → Y) (y : Y) (t : ℝ), Near X P F δ →
      (∫ x in Tube X F y (exp (-t)), f.val x ∂μ) ≤ C * exp (-v * t)

theorem normalizedMoment_cancel {m t : ℝ} (hm : 0 ≤ m) (hq : 1 < q)
    (h : normalizedMoment q v t m ≤ exp ((q - 1) * (v * T)) * m) :
    m ≤ exp (v * T) * exp (-v * t) := by
  rcases hm.eq_or_lt with hz | hp
  · rw [← hz]
    exact (mul_pos (exp_pos _) (exp_pos _)).le
  rw [normalizedMoment, ← grid_mass_power hp q, mul_assoc, ← exp_add, mul_comm _ m] at h
  have h' := Real.exp_le_exp.mp (le_of_mul_le_mul_left h hp)
  rw [← exp_add, ← Real.log_le_iff_le_exp hp]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
  linarith only [h']

variable [BorelSpace V] [IsProbabilityMeasure μ]

namespace Scheme

variable {D : Scheme μ K X η T q v ρ} {N : K → Measure V}

/-- A test cut down to a single part yields a linear mass bound. The choice of
dominating measure can be made outside this lemma, simultaneously at many roots. -/
theorem Super.bound_part (h : D.Super N)
    (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (hv : 0 ≤ v) (P : K)
    {M : Measure V} [IsFiniteMeasure M] (hM : N P ≤ M) (A : Part X P.val η) :
    (∫ x in A.piece, (Test.reverse μ M hq).val x ∂μ) ≤ exp (v * T) * exp (-v * A.time) := by
  let g := (Test.reverse μ M hq).onSet A.measurable
  have hs : A.Supports g := by
    intro x _ hx
    exact by_contra fun hx' => hx (Set.indicator_of_notMem hx' _)
  rw [← Test.avg_onSet _ A.measurable]
  apply normalizedMoment_cancel (g.avg_nonneg μ) hq
  apply (h.bound hX hμ hη hq hv P A g hs).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact ((g.power (zero_lt_one.trans hq).le).avg_mono hM).trans_eq
    (Test.reverse_test ((h.base P).trans hM) hq A.measurable)

theorem Super.common_density (h : D.Super N)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 < η)
    (hK : IsCompact K) (hq : 1 < q) (hv : 0 ≤ v) :
    CommonDensity μ K X (η/2) q v (exp (v * T)) := by
  obtain ⟨u, hu, hnet⟩ := roots_exist hK (half_pos hη)
  let lift : ↥u → K := fun i => ⟨i.val, hu i.val i.prop⟩
  letI : ∀ i : ↥u, IsFiniteMeasure (N (lift i)) := fun i => h.finite (lift i)
  let M := μ + ∑ i : ↥u, N (lift i)
  have hb : μ ≤ M := Measure.le_add_right le_rfl
  haveI : IsFiniteMeasure M := by unfold M; infer_instance
  refine ⟨Test.reverse μ M hq, Test.reverse_pos hb hq, Test.reverse_integrable hb hq, ?_⟩
  intro P hp F y t hf
  obtain ⟨Q, hQ, hd⟩ := hnet P hp
  let i : ↥u := ⟨Q, hQ⟩
  have hM : N (lift i) ≤ M := Measure.le_add_left <|
    Finset.single_le_sum (f := fun j : ↥u => N (lift j))
      (fun _ _ => bot_le) (Finset.mem_univ i)
  let A : Part X (lift i).val η :=
    ⟨Tube X F y (exp (-t)), F, y, t, (hf.compact_tube hX _ _).measurableSet,
      hf.relax (show η/2 + dist P Q ≤ η by linarith), Set.Subset.rfl⟩
  exact h.bound_part hX.measurableSet hμ hη.le hq hv (lift i) hM A

end Scheme
end JointCap
