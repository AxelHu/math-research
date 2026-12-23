import CutOverlaps.ClockPacketRenew

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical
variable {K : Set unitInterval} (q : Source K) {l m L : ℕ}

def renewal (l : ℕ) (g : Path q.A → ℝ) (x : Path q.A) :=
  ∫ y, g (renew q l (y,x)) ∂q.paths

variable {q} {g : Path q.A → ℝ} {R : Cells (Path q.A)} {S : Set (Path q.A)}

theorem renewal_int (it : Integrable g q.paths) (l : ℕ) :
    Integrable (renewal q l g) q.paths :=
  ((renew_law q l).integrable_comp it.aestronglyMeasurable |>.mpr it).integral_prod_right

theorem renewal_full (it : Integrable g q.paths) (l : ℕ) :
    (∫ x, g x ∂q.paths) = ∫ x, renewal q l g x ∂q.paths := by
  have p := renew_law q l
  have a : AEStronglyMeasurable g ((q.paths.prod q.paths).map (renew q l)) := by
    rw [p.map_eq]
    exact it.aestronglyMeasurable
  conv_lhs => rw [← p.map_eq,integral_map p.measurable.aemeasurable a]
  exact integral_prod_symm _ ((p.integrable_comp it.aestronglyMeasurable).mpr it)

theorem renewal_mean (it : Integrable g q.paths) (know : (words q.A l).refines R)
    (hs : S ∈ R.parts) :
    Step.mean q.paths S g = Step.mean q.paths S (renewal q l g) := by
  have p := renew_law q l
  have mS := R.part_meas hs
  have pre : renew q l ⁻¹' S = univ ×ˢ S := by
    ext z
    have h := know z.2 (show renew q l z ∈ (words q.A l).atPoint z.2 from
      renew_word q l z.1 z.2)
    change renew q l z ∈ S ↔ (z.1 ∈ univ ∧ z.2 ∈ S)
    simp only [Set.mem_univ,true_and]
    constructor
    · intro a
      rw [←R.eq_of_mem hs a,R.stable h]
      exact R.mem _
    · intro a
      rw [←R.eq_of_mem hs a]
      exact h
  refine Eq.trans ?_ (Step.mean_product ((p.integrable_comp it.aestronglyMeasurable).mpr it) S)
  have a : AEStronglyMeasurable g ((q.paths.prod q.paths).map (renew q l)) := by
    rw [p.map_eq]
    exact it.aestronglyMeasurable
  rw [Step.mean,Step.mean,←pre,p.measureReal_preimage mS.nullMeasurableSet]
  congr 1
  conv_lhs => rw [← p.map_eq,setIntegral_map mS a p.measurable.aemeasurable]
  rfl

end DistinctPressure.PacketGain.Clock
