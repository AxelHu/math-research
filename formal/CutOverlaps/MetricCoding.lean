import CutOverlaps.FixedCriterion

/-! The canonical coding on an arbitrary compact metric space.
All distances are used as coordinates. Only the coordinates,
not the resulting presentations, have to be indexed by X. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Shrinking

variable {A X : Type*} [MetricSpace X] [CompactSpace X] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → Action X} (h : Shrinking f) (x₀ : X)

def metric : Phase.Presentation f X := by
  let r := (Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded).choose
  have diameter (x y : X) : dist x y ≤ r :=
    (Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded).choose_spec
      (mem_univ _) (mem_univ _)
  let code : Phase.Coding A X :=
    { value := fun w z => dist (h.limitPoint x₀ w) z
      measurable := fun z => h.measurable x₀ (fun y => dist y z)
        (continuous_id.dist continuous_const)
      bound := r
      bounded := fun w z => by rw [abs_of_nonneg dist_nonneg]; exact diameter _ _
      future := fun x y eq => by rw [h.depends x₀ x y eq] }
  refine ⟨code,h.limitPoint x₀,h.step x₀,?_,?_⟩
  · exact fun x y z => abs_dist_sub_le (h.limitPoint x₀ x) (h.limitPoint x₀ y) z
  · intro x y t nt close
    have e : |dist (h.limitPoint x₀ x) (h.limitPoint x₀ y) -
      dist (h.limitPoint x₀ y) (h.limitPoint x₀ y)| ≤ t := close (h.limitPoint x₀ y)
    rw [dist_self,sub_zero,abs_of_nonneg dist_nonneg] at e
    linarith only [e,nt]

variable [MeasurableSpace X] [BorelSpace X]

theorem point_measurable : Measurable (h.limitPoint x₀) := by
  let u : ℕ → Path A → X := fun n w => (multiply f n w).map x₀
  apply measurable_of_tendsto_metrizable (f := u)
  · intro n E _
    have eq : u n ⁻¹' E = prefixEvent (fun w : Word A n => (point f n w).map x₀ ∈ E) := by
      ext y
      change (multiply f n y).map x₀ ∈ E ↔ (point f n (block 0 n y)).map x₀ ∈ E
      rw [point_eq]
    rw [eq]
    exact prefix_measurable _
  exact tendsto_pi_nhds.mpr (h.tends x₀)

def observation : Observation (Path A) X := ⟨h.limitPoint x₀,h.point_measurable x₀⟩

theorem criterion (p : Process A) (hp : p.Positive) (inj : ∀ i, Function.Injective (f i).map) :
    0 < (h.observation x₀).projection p ↔ Avoid.Moving f :=
  (h.metric x₀).projection_pos_iff (h.point_measurable x₀) p hp h inj

end CutOverlaps.Components.Shrinking
