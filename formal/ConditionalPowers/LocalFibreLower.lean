import ConditionalPowers.FibreRestriction
import ConditionalPowers.ActualSlopes
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal MeasureTheory ProbabilityTheory
namespace ConditionalPowers.LocalFibreLower
open FibreMeasure SubmeasureSlope

variable {Ω X Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

/-- Ball comparison on the law of a single coding piece. Its constants and
good-address sets may vary between observation fibres and between covers. -/
def BallData (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω→Y) (G : Ω→X) (s : ℝ) : Prop :=
    ∀ᵐ y ∂μ.map F, ∃ (T : ℕ→Set Ω) (D C : ℝ), 0<D ∧ 0<C ∧
      (∀ᵐ x ∂condDistrib id F μ y,x∈⋃ m,T m) ∧
      ∀ m z, ∀ᶠ n : ℕ in atTop,
        (((condDistrib id F μ y).restrict (T m)).map G).real (ball z (Real.exp (-(n:ℝ)))) ≤
        D*Real.exp (s*n)*(μ.map G).real (ball z (C*Real.exp (-(n:ℝ))))

theorem glue {ι : Type*} [Countable ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω→Y) (hF : Measurable F) (G : Ω→X) (hG : Measurable G)
    (S : ι→Set Ω) (hS : ∀ i,MeasurableSet (S i)) (hfull : ∀ᵐ x ∂μ,x∈⋃ i,S i)
    {s t : ℝ} (hs : 0≤s) (he : exactLocal (μ.map G) t)
    (hdata : ∀ i,BallData (μ.restrict (S i)) F G s) :
    ∀ᵐ y ∂μ.map F, ∀ᵐ z ∂(condDistrib id F μ y).map G, ∀ b<t-s,
      ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope ((condDistrib id F μ y).map G) z r := by
  let K := condDistrib id F μ
  have hall := ae_all_iff.2 (fun i => FibreRestriction.of_positive_mass μ F hF (hS i) (hdata i))
  have hres := ae_all_iff.2 (fun i => FibreRestriction.conditional_restrict μ F hF (S i) (hS i))
  have hcover := ConditionalKernel.ae_condDistrib_of_address μ hF (fun _ x=>x∈⋃ i,S i)
    (measurable_snd (MeasurableSet.iUnion hS)) hfull
  have hc : (K.map G) ∘ₘ μ.map F = μ.map G := by
    rw [←Measure.map_comp _ _ hG,condDistrib_comp_map hF.aemeasurable measurable_id.aemeasurable]
    simp
  let P (z : X) := z∈(μ.map G).support ∧ Tendsto (localSlope (μ.map G) z) (𝓝[>] 0) (𝓝 t)
  have hsrc : ∀ᵐ y ∂μ.map F, ∀ᵐ z ∂(K y).map G, P z := by
    have hsupp : ∀ᵐ z ∂μ.map G, z∈(μ.map G).support := Measure.support_mem_ae
    have H : ∀ᵐ z ∂(K.map G) ∘ₘ μ.map F, P z := hc ▸ (hsupp.and he)
    simpa only [Kernel.map_apply _ hG] using Measure.ae_ae_of_ae_comp H
  filter_upwards [hall,hres,hcover,hsrc] with y hdata hres hcover hsrc
  let ν := (K y).map G
  let Q (i : ι) := condDistrib id F (μ.restrict (S i)) y
  change ∀ᵐ x ∂K y,x∈⋃ i,S i at hcover
  have hμ : K y ≤ Measure.sum (fun i=> (K y).restrict (S i)) := by
    simpa only [Measure.restrict_eq_self_of_ae_mem hcover] using
       (Measure.restrict_iUnion_le (μ:=K y) (s:=S))
  have hM := Measure.map_mono hμ hG
  rw [Measure.map_sum hG.aemeasurable] at hM
  apply (Measure.absolutelyContinuous_of_le hM) (Measure.ae_sum_iff.mpr ?_)
  intro i
  by_cases hi : K y (S i)=0
  · rw [hres i,hi,zero_smul,Measure.map_zero]; simp
  obtain ⟨T,D,C,hD,hC,hcov,hb⟩ := hdata i hi
  have heq : (K y).restrict (S i) = (K y (S i)) • Q i := hres i
  have hcT : ∀ᵐ x ∂(K y).restrict (S i),x∈⋃ m,T m := by
    rw [heq]; exact (Measure.smul_absolutelyContinuous (c:=K y (S i))) hcov
  apply ae_map_of_restriction_exhaustion _ G hG T hcT
  intro m
  let η := (((K y).restrict (S i)).restrict (T m)).map G
  have hpart : η ≤ ν := Measure.map_mono (Measure.restrict_le_self.trans Measure.restrict_le_self) hG
  apply ae_lower_from_comparison_and_discrete_bound (μ.map G) ν η hpart hC hD hs
    ((Measure.absolutelyContinuous_of_le hpart) hsrc) (ConditionalMixtures.part_comparison _ _ hpart)
  apply Eventually.of_forall
  intro z
  have hle : η ≤ ((Q i).restrict (T m)).map G := by
    dsimp [η];rw [heq,Measure.restrict_smul,Measure.map_smul]
    intro U
    rw [Measure.smul_apply,smul_eq_mul]
    exact (mul_le_mul_left (prob_le_one (μ:=K y) (s:=S i)) _).trans_eq (one_mul _)
  have hr : (μ.restrict (S i)).map G ≤ μ.map G := Measure.map_mono Measure.restrict_le_self hG
  filter_upwards [hb m z] with n hn
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (hle _)).trans (hn.trans ?_)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (hr _)) (by positivity)

#print axioms glue
end ConditionalPowers.LocalFibreLower
