import CutOverlaps.PacketGainSlotsLaw

/-! Many old records give a bijective record of their templates
and a single word containing all of their independent choices. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace SlotLaw.Template
open Line

variable {S : SlotLaw G} {o : Source K} {r : Original G o} (t : Template S o r)

def batch (m : ℕ) : Word t.T m × Word S.A (m*o.slots) ≃ Word o.A m where
  toFun z i := t.build (z.1 i,slice z.2 i)
  invFun v :=
    (fun i => (t.build.symm (v i)).1,fun j =>
      (t.build.symm (v (finProdFinEquiv.symm j).1)).2 (finProdFinEquiv.symm j).2)
  left_inv z := by
    apply Prod.ext
    · funext i
      simp only [Equiv.symm_apply_apply]
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply,slice]
  right_inv v := by
    funext i
    apply t.build.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Prod.ext
    · rfl
    funext j
    simp only [slice,Equiv.symm_apply_apply]

theorem batch_weight (x : Word t.T m) (v : Word S.A (m*o.slots)) :
    (Clock.row o m).real {t.batch m (x,v)} = (∏ i, t.mass (x i)) * Iid.weight S.ν v := by
  rw [row_weight]
  change (∏ i, o.ν.real {t.build (x i,slice v i)}) = _
  simp only [t.weight,Finset.prod_mul_distrib,weight_rows]

theorem batch_placed (x : Word t.T m) :
    S.Placed (fun v => r.row (t.batch m (x,v))) :=
  row_placed r (fun i z => t.build (x i,z)) (fun i => t.placed (x i))

end SlotLaw.Template
end DistinctPressure.PacketGain
