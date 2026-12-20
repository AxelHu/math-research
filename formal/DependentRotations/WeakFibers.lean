import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Right translation on an arbitrary sum of probability spaces

Coordinates may be uncountable. Only the test vector, not the ambient
space or the group action, will be truncated to finitely many labels.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {I G K : Type*} [Group K] [MeasurableSpace G] {μ : Measure G}

abbrev FiberSpace (I : Type*) (μ : Measure G) := lp (fun _ : I => Lp ℝ 2 μ) 2

/-- Coordinates of a right action which preserves the fiber measure. -/
structure FiberFlow (K I : Type*) [Group K] (μ : Measure G) where
  index : K → I ≃ I
  fiber : K → I → G → G
  mp : ∀ k i, MeasurePreserving (fiber k i) μ μ
  index_one : ∀ i, index 1 i = i
  fiber_one : ∀ i g, fiber 1 i g = g
  index_mul : ∀ k l i, index (k*l) i = index l (index k i)
  fiber_mul : ∀ k l i g, fiber (k*l) i g = fiber l (index k i) (fiber k i g)

namespace FiberFlow

def project (μ : Measure G) (i : I) : FiberSpace I μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    (show FiberSpace I μ →ₗ[ℝ] Lp ℝ 2 μ from
      { toFun := fun x => x i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }) 1
    (fun x => by simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num) x i)

theorem project_bound (i : I) (x : FiberSpace I μ) : ‖project μ i x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x i

variable (a : FiberFlow K I μ)

def pull (k : K) (x : FiberSpace I μ) : FiberSpace I μ :=
  ⟨fun i => Lp.compMeasurePreserving _ (a.mp k i) (x (a.index k i)), by
    have h : 0 < (2 : ENNReal).toReal := by norm_num
    apply (memℓp_gen_iff h).2
    simp only [Lp.norm_compMeasurePreserving]
    exact (a.index k).summable_iff.mpr ((lp.memℓp x).summable h)⟩

theorem pull_ae (k : K) (x : FiberSpace I μ) (i : I) :
    ⇑(a.pull k x i) =ᵐ[μ] (x (a.index k i)) ∘ (a.fiber k i) :=
  Lp.coeFn_compMeasurePreserving _ (a.mp k i)

@[simp] theorem pull_one (x : FiberSpace I μ) : a.pull 1 x = x := by
  apply lp.ext
  funext i
  apply Lp.ext
  simpa only [a.index_one, show a.fiber 1 i = id by funext g; exact a.fiber_one i g,
    Function.comp_id] using a.pull_ae 1 x i

theorem pull_mul (k l : K) (x : FiberSpace I μ) :
    a.pull (k*l) x = a.pull k (a.pull l x) := by
  apply lp.ext
  funext i
  apply Lp.ext
  refine (a.pull_ae _ _ _).trans (Filter.EventuallyEq.symm
    ((a.pull_ae k _ i).trans (((a.mp k i).quasiMeasurePreserving.ae_eq
      (a.pull_ae l x (a.index k i))).trans ?_)))
  simp only [a.index_mul, Function.comp_def, a.fiber_mul, Filter.EventuallyEq.rfl]

theorem pull_norm (k : K) (x : FiberSpace I μ) : ‖a.pull k x‖ = ‖x‖ := by
  have h : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h, lp.norm_eq_tsum_rpow h]
  simp only [pull, Lp.norm_compMeasurePreserving]
  exact congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
    ((a.index k).tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal))

/-- Pullback gives the required genuine representation by linear isometries. -/
def op (k : K) : FiberSpace I μ ≃ₗᵢ[ℝ] FiberSpace I μ where
  toFun := a.pull k
  invFun := a.pull k⁻¹
  left_inv := fun x => by rw [← a.pull_mul, inv_mul_cancel, a.pull_one]
  right_inv := fun x => by rw [← a.pull_mul, mul_inv_cancel, a.pull_one]
  map_add' x y := by
    apply lp.ext
    funext i
    exact map_add (Lp.compMeasurePreservingₗᵢ ℝ _ (a.mp k i)) (x (a.index k i)) (y (a.index k i))
  map_smul' r x := by
    apply lp.ext
    funext i
    exact map_smul (Lp.compMeasurePreservingₗᵢ ℝ _ (a.mp k i)) r (x (a.index k i))
  norm_map' := a.pull_norm k

theorem op_mul (k l : K) : a.op (k*l) = (a.op l).trans (a.op k) :=
  LinearIsometryEquiv.ext (a.pull_mul k l)

theorem op_inv (k : K) : a.op k⁻¹ = (a.op k).symm := LinearIsometryEquiv.ext fun _ => rfl

end FiberFlow
end DependentRotations.Mixing
