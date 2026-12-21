import CutOverlaps.LagMultiplicity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Word-dependent rows can have infinite support in the
integer level. Their entire mass is bounded by the length.
The collision cost is therefore a convergent series. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

structure Profile (A : Type*) (n : ℕ) where
  weight : Word A n → ℤ → ℝ
  nn : ∀ w h, 0 ≤ weight w h
  one : ∀ w h, weight w h ≤ 1
  total : ∀ w T, ∑ h ∈ T, weight w h ≤ n

namespace Profile
variable {A : Type*} {n : ℕ} (b : Profile A n)

def cost (u v : Word A n) (a c : ℤ) := ∑' h : ℤ, b.weight u h * b.weight v (h+a-c)

theorem finite_cost (u v : Word A n) (a c : ℤ) (T : Finset ℤ) :
    ∑ h ∈ T, b.weight u h * b.weight v (h+a-c) ≤ n :=
  (sum_le_sum fun h _ => mul_le_of_le_one_right (b.nn u h) (b.one v _)).trans (b.total u T)

theorem summable (u v : Word A n) (a c : ℤ) :
    Summable (fun h : ℤ => b.weight u h * b.weight v (h+a-c)) :=
  summable_of_sum_le (fun _ => mul_nonneg (b.nn _ _) (b.nn _ _)) (b.finite_cost u v a c)

theorem cost_bounds (u v : Word A n) (a c : ℤ) :
    0 ≤ b.cost u v a c ∧ b.cost u v a c ≤ n :=
  ⟨tsum_nonneg (fun _ => mul_nonneg (b.nn _ _) (b.nn _ _)),
    (b.summable u v a c).tsum_le_of_sum_le (b.finite_cost u v a c)⟩

theorem translated (u : Word A n) (a : ℤ) (T : Finset ℤ) :
    ∑ t ∈ T, b.weight u (t-a) ≤ n := by
  have inj : Set.InjOn (fun t => t-a) (T : Set ℤ) := fun _ _ _ _ h => sub_left_inj.mp h
  simpa only [sum_image inj] using b.total u (T.image (fun t => t-a))

theorem product (u v : Word A n) (a c : ℤ) (T : Finset ℤ) :
    ∑ t ∈ T, b.weight u (t-a) * b.weight v (t-c) ≤ b.cost u v a c := by
  have inj : Set.InjOn (fun t => t-a) (T : Set ℤ) := fun _ _ _ _ h => sub_left_inj.mp h
  have le := (b.summable u v a c).sum_le_tsum (T.image (fun t => t-a))
    (fun _ _ => mul_nonneg (b.nn _ _) (b.nn _ _))
  simpa only [sum_image inj,sub_add_cancel] using le

end Profile
end CutOverlaps.Lags
