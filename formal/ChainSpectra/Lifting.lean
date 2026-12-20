import ChainSpectra.Intersection

/-! Compactness lifts every image derivative to the corresponding
derivative of the domain. -/

open Set Order
namespace ChainSpectra

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {K : Set X} {f : X → Y}

theorem compact_tower (hc : IsCompact K) (a : Ordinal) : IsCompact (tower K a) :=
  hc.of_isClosed_subset (tower_closed hc.isClosed a) (tower_subset _ _)

theorem lift_tower (hc : IsCompact K) (hf : ContinuousOn f K) (a : Ordinal) :
    tower (f '' K) a ⊆ f '' tower K a := by
  have hi := (hc.image_of_continuousOn hf).isClosed
  induction a using Ordinal.limitRecOn with
  | zero => simp only [tower_zero,subset_refl]
  | succ a ih =>
    rw [tower_succ hi,tower_succ hc.isClosed]
    exact (derivedSet_mono _ _ ih).trans
      (lift_derived (compact_tower hc a) (hf.mono (tower_subset K a)))
  | limit a ha ih =>
    letI : Nonempty (Iio a) := ha.nonempty_Iio.to_subtype
    rw [tower_limit _ ha,tower_limit K ha]
    have h := image_inter (A := fun b : Iio a => tower K b.val)
      (fun _ _ h => tower_anti K h) (fun b => compact_tower hc b.val)
      (fun b => hf.mono (tower_subset K b.val))
    rw [← h]
    exact iInter_mono fun b => ih b.val b.property

end ChainSpectra
