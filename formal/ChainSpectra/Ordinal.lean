import ChainSpectra.Intersection
import ChainSpectra.Push

/-! Transfinite identity for every closed hereditary family. -/

open Set Order
namespace ChainSpectra

universe v

variable {I Y : Type*} {K : Set (Set I)}

theorem Hereditary.tower (hk : Hereditary K) (hc : IsClosed K) (a : Ordinal.{v}) :
    Hereditary (ChainSpectra.tower K a) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [tower_zero] using hk
  | succ a ih =>
    rw [tower_succ hc]
    exact ih.derived (tower_closed hc a)
  | limit a ha ih =>
    rw [tower_limit _ ha]
    intro s t hs hts
    exact mem_iInter.mpr fun b => ih b.val b.property (mem_iInter.mp hs b) hts

theorem tower_image [TopologicalSpace Y] [T2Space Y] {f : Set I → Y}
    (hk : Hereditary K) (hclosed : IsClosed K) (hf : ContinuousOn f K)
    (hc : LocalCondition K f) (a : Ordinal.{v}) :
    tower (f '' K) a = f '' tower K a := by
  have hi := (hclosed.isCompact.image_of_continuousOn hf).isClosed
  induction a using Ordinal.limitRecOn with
  | zero => simp only [tower_zero]
  | succ a ih =>
    rw [tower_succ hi,ih,tower_succ hclosed]
    exact derived_image (hk.tower hclosed a) (tower_closed hclosed a)
      (hf.mono (tower_subset K a)) (hc.mono (tower_subset K a))
  | limit a ha ih =>
    letI : Nonempty (Iio a) := ⟨⟨⊥,ha.bot_lt⟩⟩
    rw [tower_limit _ ha,tower_limit K ha]
    calc
      _ = ⋂ b : Iio a, f '' tower K b.val := by
        congr 1
        exact funext fun b => ih b.val b.property
      _ = _ := image_inter (A := fun b : Iio a => tower K b.val)
        (fun _ _ h => tower_anti K h) (fun b => (tower_closed hclosed b.val).isCompact)
        (fun b => hf.mono (tower_subset K b.val))

end ChainSpectra
