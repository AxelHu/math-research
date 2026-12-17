import GaussianPins.Law
import Mathlib.MeasureTheory.Measure.Support

/-!
# Every coded point belongs to the support
-/
noncomputable section
open MeasureTheory Measure Set Filter Topology
namespace GaussianPins
variable {m : ℕ} [NeZero m]

lemma cylinder_neighborhood (x : ℕ → Fin m) {U : Set (ℕ → Fin m)}
    (h : U ∈ 𝓝 x) : 0 < productLaw m U := by
  rw [nhds_pi,Filter.mem_pi'] at h
  obtain ⟨I,t,ht,hs⟩ := h
  let T (i : ℕ) : Set (Fin m) := {x i}
  have hi : (I : Set ℕ).pi T ⊆ U := by
    intro y hy
    apply hs
    intro i hi
    rw [show y i = x i from hy i hi]
    exact mem_of_mem_nhds (ht i)
  refine lt_of_lt_of_le ?_ (measure_mono hi)
  rw [productLaw,infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [pos_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [symbol,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

theorem System.subset_support (S : System m) (v : Circle) :
    project v '' S.attractor ⊆ (S.natural.map (project v)).support := by
  rw [S.projected_law]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  apply (mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hi)
  have hf := (continuous_project v).comp S.code_continuous
  rw [Measure.map_apply hf.measurable Metric.isOpen_ball.measurableSet]
  exact cylinder_neighborhood x (hf.continuousAt (Metric.ball_mem_nhds _ hr))

end GaussianPins
