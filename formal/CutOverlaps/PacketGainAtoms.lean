import CutOverlaps.PacketGainBernoulli
import DistinctPressure.ComponentEntropy
import CutOverlaps.BookDraws

/-! Entropies computed by summing fiber masses on a finite support
are the entropies of the corresponding partitions on the packet path. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open scoped Classical
namespace DistinctPressure.PacketGain
open Cells Dictionary Line

variable {A X V : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν]

theorem atom_sum (v : A → V) (x : A) :
    ν.real ((label v).atPoint x) =
      CollisionSum.mass (fun y => ν.real {y}) v x := by
  let S := Finset.univ.filter (fun y => v y = v x)
  have e : (label v).atPoint x = ⋃ y ∈ S, ({y} : Set A) := by
    ext z
    change v z = v x ↔ _
    simp [S]
  have dis : Set.PairwiseDisjoint (↑S : Set A) (fun i => ({i} : Set A)) :=
    fun _ _ _ _ ne => Set.disjoint_singleton.mpr ne
  rw [e, measureReal_biUnion_finset dis (fun _ _ => measurableSet_singleton _)]
  rfl

theorem price_eq (v : A → V) :
    Dictionary.price ν v = CollisionSum.entropy (fun y => ν.real {y}) v := by
  have score_eq (x : A) :
      score ν univ (label v) (blank A) x = CutOverlaps.bits
        (CollisionSum.mass (fun y => ν.real {y}) v x) := by
    rw [← atom_sum]
    simp [score, pointCost, pair_unit, CutOverlaps.bits]
  rw [Dictionary.price, entropy, setIntegral_univ, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul,score_eq,CutOverlaps.bits,CollisionSum.entropy,← mul_div_assoc,
    mul_neg,Finset.sum_neg_distrib,neg_div,Finset.sum_div]

def symbol (v : A → V) : Cells (Path A) := (label v).read (measurable_pi_apply (0 : ℤ))

theorem symbol_known (v : A → V) : (words A 1).refines (symbol v) := by
  intro w z hz
  have h : block 0 1 z = block 0 1 w := hz
  exact congrArg v (show z 0 = w 0 by simpa [block] using congrFun h 0)

theorem symbol_price (v : A → V) :
    entropy (Line.independent ν) univ (symbol v) (blank _) = Dictionary.price ν v := by
  have e : (Line.independent ν).map (fun w => w 0) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℤ => ν) 0
  have h := read_entropy (measurable_pi_apply (0 : ℤ)) (Line.independent ν) (label v) (blank A)
  rw [e] at h
  exact h

theorem price_on_support [Fintype X] (u : A → X) {p : X → ℝ}
    (law : ∀ x, ν.real (u ⁻¹' {x}) = p x) (v : X → V) :
    Dictionary.price ν (v ∘ u) = CollisionSum.entropy p v := by
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have meas : Measurable u := measurable_of_finite _
  haveI : IsProbabilityMeasure (ν.map u) := Measure.isProbabilityMeasure_map meas.aemeasurable
  have e : (fun x => (ν.map u).real {x}) = p := by
    funext x
    rw [measureReal_def,Measure.map_apply meas (measurableSet_singleton x)]
    exact law x
  rw [← e, ← price_eq]
  exact read_entropy meas ν (label v) (blank X)

theorem component_price [Fintype X] [MetricSpace X] (u : A → X) {p : X → ℝ}
    (law : ∀ x, ν.real (u ⁻¹' {x}) = p x) (R t : ℝ) :
    entropy (Line.independent ν) univ (symbol (Scale.part R t ∘ u)) (blank _) =
      Scale.score p R t := by
  rw [symbol_price]
  exact price_on_support ν u law _

end DistinctPressure.PacketGain
