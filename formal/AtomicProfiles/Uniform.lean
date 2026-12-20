import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Support

/-! Uniform measures on finite invariant sets. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {s : Set α} {T : α → α}

lemma uniform_preserving (hs : s.Finite) (ht : Measurable T)
    (hi : Set.InjOn T s) (hm : Set.MapsTo T s s) :
    MeasurePreserving T (uniformOn s) (uniformOn s) := by
  have he : T '' s = s := hs.eq_of_subset_of_encard_le' hm.image_subset
    hi.encard_image.ge
  refine ⟨ht, ?_⟩
  ext t hm'
  have hc := (hi.mono (Set.inter_subset_left (t := T ⁻¹' t))).encard_image
  rw [Set.image_inter_preimage, he] at hc
  rw [Measure.map_apply ht hm', uniformOn, cond_apply hs.measurableSet,
    cond_apply hs.measurableSet, Measure.count_apply (hs.measurableSet.inter (ht hm')),
    Measure.count_apply (hs.measurableSet.inter hm'), hc]

lemma uniform_support [TopologicalSpace α] [T1Space α] (hs : s.Finite) :
    (uniformOn s).support = s := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed hs.isClosed
    rw [MeasureTheory.mem_ae_iff, uniformOn_eq_zero_iff hs, Set.inter_compl_self]
  · intro x hx
    rw [Measure.support_eq_forall_isOpen]
    intro t hxt _
    apply pos_iff_ne_zero.mpr
    rw [Ne, uniformOn_eq_zero_iff hs]
    exact Set.Nonempty.ne_empty ⟨x, hx, hxt⟩

end AtomicProfiles
