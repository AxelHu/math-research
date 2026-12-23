import CutOverlaps.PlaceSelectSplitStationary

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

def drift (K : Set ℂ) (φ : A → ℂ → ℂ) (U : List A) (z : K) := Shield.cost φ U z

theorem drift_continuous (d : Disks.Ground F K D I V i r) (U : List A) :
    Continuous (drift K φ U) := by
  have hc : Continuous (fun x : K => deriv (run U) x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((F.hol U).deriv _ (d.base.core.sub x.property)).continuousAt.comp
        continuous_subtype_val.continuousAt
  exact ((hc.norm.log (fun x => (Shield.positive d.base U
    (interior_subset (d.base.sub x.property))).ne')).neg).div_const _

omit [Fintype A] in
@[simp] theorem drift_empty (x : K) : drift K φ [] x = 0 := by
  simp [drift,Shield.cost,RealMultipliers.word,bits]

theorem drift_append (d : Disks.Ground F K D I V i r) (U W : List A) (x : K) :
    drift K φ (U ++ W) x = drift K φ U (act d.base.core W x) + drift K φ W x :=
  Shield.cost_append d.base U W (interior_subset (d.base.sub x.property))

namespace Sep
variable (p : Sep d a)

def mean (U : List A) := ∫ x, drift K φ U x ∂p.law

def χ := p.avg (p.mean)

def rate := p.info / p.χ

theorem integrable (U : List A) : Integrable (drift K φ U) (p.law) :=
  by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp d.base.core.compact
    exact (drift_continuous d U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bounds (U : List A) : (loss φ I U) ≤ p.mean U ∧ p.mean U ≤ charge d U := by
  have low := integral_mono (μ := p.law) (integrable_const (loss φ I U))
    (p.integrable U) (fun x => loss_le d U (interior_subset (d.base.sub x.property)))
  have high := integral_mono (μ := p.law) (p.integrable U)
    (integrable_const (charge d U)) (fun x => upper d U (interior_subset (d.base.sub x.property)))
  simpa only [integral_const,probReal_univ,one_smul,mean] using And.intro low high

theorem χ_pos : 0 < p.χ := by
  apply zero_lt_one.trans_le
  calc
    (1:ℝ) = ∑ i, p.w i * 1 := by rw [←Finset.sum_mul,p.total,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((p.steep i).trans (p.bounds (p.word i)).1) (p.positive i).le

theorem rate_ge (pos : 0 ≤ a) : a ≤ p.rate := by
  rw [rate,le_div_iff₀ (p.χ_pos),χ,Draw.avg,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (p.positive i).le
  have h := Pressure.bits_le (p.positive i) (p.pay i)
  rw [tolerance,Pressure.bits_two_rpow] at h
  exact (mul_le_mul_of_nonneg_left (p.bounds _).2 pos).trans (le_neg.mpr h)


theorem integrate (f : K → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂p.law) = ∑ i, p.w i * (∫ x, f (act d.base.core (p.word i) x) ∂p.law) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp d.base.core.compact
  have mp := Draw.preserved d.base.core p.law p.toDraw p.initial
  have hi := mp.integrable_comp_of_integrable
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  conv_lhs => rw [←mp.map_eq, integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]
  change Integrable (fun x => f (evaluate d.base.core p.word x)) _ at hi
  rw [integral_prod _ hi,integral_fintype Integrable.of_finite]
  simp only [Draw.weight,smul_eq_mul,evaluate]

end Sep
end Split

end CutOverlaps.History.Sets
