import OrbitImages.Linear.Clopen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Continuous real linear actions, and the subspace fixed by the
identity component. No topology on a Grassmannian is required. -/

noncomputable section
open Set Filter Topology

namespace OrbitLinear

structure Action (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  app : G → E →ₗ[ℝ] E
  unit : ∀ x, app 1 x = x
  mul : ∀ g h x, app (g*h) x = app g (app h x)
  cont : Continuous (fun p : G × E => app p.1 p.2)

namespace Action

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Action G E)

theorem cont_at (x : E) : Continuous (fun g => A.app g x) :=
  A.cont.comp (continuous_id.prodMk continuous_const)

theorem cont_map (g : G) : Continuous (fun x => A.app g x) :=
  A.cont.comp (continuous_const.prodMk continuous_id)

def fixed : Submodule ℝ E where
  carrier := {x | ∀ h ∈ connectedComponent (1 : G), A.app h x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy h hh := by rw [map_add, hx h hh, hy h hh]
  smul_mem' c _ hx h hh := by rw [map_smul, hx h hh]

theorem fixed_iff (x : E) : x ∈ A.fixed ↔
    ∀ h ∈ connectedComponent (1 : G), A.app h x = x := Iff.rfl

theorem closed_fixed : IsClosed (A.fixed : Set E) := by
  have r : (A.fixed : Set E) = ⋂ h ∈ connectedComponent (1 : G), {x | A.app h x = x} := by
    ext x
    simp only [SetLike.mem_coe, fixed_iff, mem_iInter, mem_setOf_eq]
  rw [r]
  exact isClosed_biInter fun h _ => isClosed_eq (A.cont_map h) continuous_id

theorem invariant [IsTopologicalGroup G] {x : E} (hx : x ∈ A.fixed) (g : G) :
    A.app g x ∈ A.fixed := by
  intro h hh
  have hc : Continuous (fun k : G => g⁻¹ * k * g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hj := hc.image_connectedComponent_subset 1
    (mem_image_of_mem (fun k : G => g⁻¹ * k * g) hh)
  simp only [mul_one, inv_mul_cancel] at hj
  have eq := (A.fixed_iff x).1 hx _ hj
  calc
    A.app h (A.app g x) = A.app (h*g) x := (A.mul h g x).symm
    _ = A.app (g*(g⁻¹*h*g)) x := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = A.app g x := by rw [A.mul, eq]

end Action
end OrbitLinear
