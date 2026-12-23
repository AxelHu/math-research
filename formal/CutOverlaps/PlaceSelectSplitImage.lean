import CutOverlaps.PlaceSelectSplitRestart

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable (c : Core F K)
def act (U : List A) (x : K) : K := ⟨run U x,c.stable U x.property⟩

omit [Fintype A] in
theorem act_continuous (U : List A) : Continuous (act c U) :=
  Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x =>
    ((F.hol U _ (c.sub x.property)).continuousAt.comp continuous_subtype_val.continuousAt)) _

omit [Fintype A] in
theorem act_append (U W : List A) : act c (U++W) = act c U ∘ act c W := by
  funext z
  apply Subtype.ext
  exact congrFun (RealMultipliers.word_append φ U W) z

abbrev Test (A : Type*) := (List A → ℝ) → ℝ

def stationary (μ : Measure K) (T : Test A) :=
  ∀ S : Set K, MeasurableSet S → μ.real S = T (fun U => μ.real (act c U ⁻¹' S))

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (P : X → List A)
    (μ : Measure K) [IsProbabilityMeasure μ]

def evaluate (z : X × K) := act c (P z.1) z.2

omit [IsProbabilityMeasure μ] [Fintype A] in
theorem eval_meas : Measurable (evaluate c P) :=
  measurable_from_prod_countable_right (fun i => (act_continuous c (P i)).measurable)

def image := (ν.prod μ).map (evaluate c P)

instance image_prob : IsProbabilityMeasure (image c ν P μ) :=
  Measure.isProbabilityMeasure_map (eval_meas c P).aemeasurable

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [Fintype A] in
theorem eval_map : MeasurePreserving (evaluate c P) (ν.prod μ) (image c ν P μ) :=
  ⟨eval_meas c P,rfl⟩

def expect : Test A := fun g => ∑ i, ν.real {i} * g (P i)

omit [Fintype A] in
theorem image_real {S : Set K} (mS : MeasurableSet S) :
    (image c ν P μ).real S = expect ν P (fun U => μ.real (act c U ⁻¹' S)) := by
  rw [measureReal_def,image,Measure.map_apply (eval_meas c P) mS,
    Measure.prod_apply (mS.preimage (eval_meas c P)),lintegral_fintype]
  simp only [expect,measureReal_def]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul,mul_comm]
  rfl

omit [Fintype A] in
theorem Draw.preserved (p : Draw A) (fixed : stationary c μ p.avg) :
    MeasurePreserving (evaluate c p.word) (p.ν.prod μ) μ := by
  have law : image c p.ν p.word μ = μ := by
    ext S mS
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (image c p.ν p.word μ).real S = μ.real S
    rw [image_real _ _ _ _ mS,fixed S mS]
    simp only [expect,p.weight,avg]
  exact ⟨eval_meas c p.word,law⟩

end Split

end CutOverlaps.History.Sets
