import DependentRotations.WeakCompression

/-!
# A complex matrix block for a real operator commuting with a subgroup
-/

noncomputable section
namespace DependentRotations.Mixing
open Module TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W : Submodule ℂ (ℂ ⊗[ℝ] E)} (p : (ℂ ⊗[ℝ] E) →ₗ[ℂ] W) (b : Basis ι ℂ W)

theorem complexify_real_smul (r : ℝ) (Y : E →L[ℝ] E) :
    complexifyOperator (r • Y) = (r:ℂ) • complexifyOperator Y := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv]
  | tmul z x =>
    change z ⊗ₜ[ℝ] (r • Y x) = (r:ℂ) • (z ⊗ₜ[ℝ] Y x)
    rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul']
    rfl

def eigenBlock : (E →L[ℝ] E) →ₗ[ℝ] Matrix ι ι ℂ where
  toFun X := LinearMap.toMatrix b b (compression p (complexifyOperator X))
  map_add' X Y := by rw [map_add,map_add,map_add]
  map_smul' r X := by
    rw [complexify_real_smul,map_smul,map_smul]
    ext i j
    change (r:ℂ) * _ = r • (_ : ℂ)
    rw [Complex.real_smul]

theorem eigenBlock_apply (Y : E →L[ℝ] E) :
    eigenBlock p b Y = LinearMap.toMatrix b b (compression p (complexifyOperator Y)) := rfl

theorem eigenBlock_one (hp : ∀ x : W, p x.val = x) : eigenBlock p b 1 = 1 := by
  rw [eigenBlock_apply,complexify_one,compression_one p hp,LinearMap.toMatrix_one]

theorem eigenBlock_mul (hp : ∀ x : W, p x.val = x) (X Y : E →L[ℝ] E)
    (hY : ∀ x : W, complexifyOperator Y x.val ∈ W) :
    eigenBlock p b (X*Y) = eigenBlock p b X * eigenBlock p b Y := by
  rw [eigenBlock_apply,complexify_mul,compression_mul p hp _ _ hY,LinearMap.toMatrix_mul,
    eigenBlock_apply,eigenBlock_apply]

theorem eigenBlock_scalar (hp : ∀ x : W, p x.val = x) (X : E →L[ℝ] E) (z : ℂ)
    (hx : ∀ x : W, complexifyOperator X x.val = z • x.val) :
    eigenBlock p b X = z • 1 := by
  rw [eigenBlock_apply,compression_scalar p hp _ _ hx,map_smul,LinearMap.toMatrix_one]

end DependentRotations.Mixing
