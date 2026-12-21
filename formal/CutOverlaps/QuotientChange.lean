import CutOverlaps.QuotientDual

/-! A small motion of the basis is implemented by a global
linear change of coordinates. Its inverse is bounded by two
and is uniformly close to the identity. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Finset
variable {K I : Type*} [Fintype K] {V : Plane K}
    {v w : I → Space K} {δ : ℝ}

structure Change (V : Plane K) (v w : I → Space K) (δ : ℝ) where
  back : Endo K
  axis : ∀ i, back (w i) = v i
  small : ‖back‖ ≤ 2
  lower : ∀ x, ‖x‖ ≤ 2*‖back x‖
  near : ‖perpendicular V - (perpendicular V).comp back‖ ≤ δ

theorem change_of_perturbation (V : Plane K) (pd : 0 < δ)
    (T : Endo K) (maps : ∀ i, T (v i) = w i)
    (small : ∀ x, ‖T x - x‖ ≤ min (1/2) (δ/2) * ‖x‖) :
    Nonempty (Change V v w δ) := by
  have high (x) : ‖T x - x‖ ≤ (1/2)*‖x‖ :=
    (small x).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have lb (x) : ‖x‖ ≤ 2*‖T x‖ := by
    have h := norm_le_norm_sub_add x (T x)
    rw [norm_sub_rev] at h
    linarith only [h,high x]
  have ub (x) : ‖T x‖ ≤ 2*‖x‖ := by
    linarith only [norm_le_norm_sub_add (T x) x,high x,norm_nonneg x]
  have inj : Function.Injective T.toLinearMap := by
    intro x y e
    change T x = T y at e
    have h := lb (x-y)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let e := LinearEquiv.ofBijective T.toLinearMap ⟨inj,LinearMap.surjective_of_injective inj⟩
  let B : Endo K := e.symm.toLinearMap.toContinuousLinearMap
  have left (x) : B (T x) = x := e.symm_apply_apply x
  have right (x) : T (B x) = x := e.apply_symm_apply x
  have low (x) : ‖B x‖ ≤ 2*‖x‖ := by simpa only [right x] using lb (B x)
  refine ⟨⟨B,fun i => by rw [←maps,left],B.opNorm_le_bound (by norm_num) low,?_,?_⟩⟩
  · intro x
    simpa only [right x] using ub (B x)
  apply ContinuousLinearMap.opNorm_le_bound _ pd.le
  intro x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,←map_sub]
  refine ((perpendicular V).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (projection_size V)).trans ?_)
  have h := (small (B x)).trans
    (mul_le_mul (min_le_right _ _) (low x) (norm_nonneg _) (half_pos pd).le)
  rw [right] at h
  linarith only [h]

end CutOverlaps.Dictionary.Past.Quotient
