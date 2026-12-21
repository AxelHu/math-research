import CutOverlaps.RungShift

/-! A family of reference cell representatives. Only
the common values on cells and exact recovery at the
terminal level enter the pair estimate. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Transfer

variable {K : Type*} [Fintype K]

abbrev Space (K : Type*) := EuclideanSpace ℝ K

structure Readers (K : Type*) [Fintype K] where
  value : (K → Fin 3) → ℕ → Space K → Space K
  fixed : ∀ θ n x y, ((Dyadic.euclidean K).three θ).cell n x =
      ((Dyadic.euclidean K).three θ).cell n y → value θ n x = value θ n y

namespace Readers

variable (r : Readers K)

def track (θ : K → Fin 3) (x : Space K) (n : ℕ) := r.value θ n x

def motion (x : Space K) (k : ℕ) := ∑ θ, jump (r.track θ x) k

theorem nn (x : Space K) (k : ℕ) : 0 ≤ r.motion x k :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem dominates (θ : K → Fin 3) (x : Space K) (k : ℕ) :
    jump (r.track θ x) k ≤ r.motion x k :=
  single_le_sum (f := fun e => jump (r.track e x) k) (fun _ _ => sq_nonneg _) (mem_univ θ)

theorem pair (x y : Space K) {s b B T : ℕ}
    (beyond : b+B < s) (small : (2:ℝ)^s * dist x y ≤ 2^B/4)
    (separated : x=y ∨ 1/4 < (2:ℝ)^T * dist x y)
    (endx : ∀ θ, r.value θ T x = x) (endy : ∀ θ, r.value θ T y = y) :
    (2:ℝ)^s * dist x y ≤
      32*reserve B s b T (r.motion x) + 32*reserve B s b T (r.motion y) := by
  rcases separated with eq|sep
  · subst y
    rw [dist_self,mul_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (reserve_nn _ _ _ _ (r.nn _)))
      (mul_nonneg (by norm_num) (reserve_nn _ _ _ _ (r.nn _)))
  obtain ⟨t,old,valid,stop,large,near⟩ := last dist_nonneg beyond small sep
  obtain ⟨θ,h⟩ := together x y t near
  have a : r.track θ x T = x := endx θ
  have d : r.track θ y T = y := endy θ
  have bound := summed (r.track θ x) (r.track θ y) old valid stop.le (r.fixed θ t x y h)
    (by rwa [a,d]) _ _ (r.dominates θ x) (r.dominates θ y)
  rwa [a,d] at bound

end Readers
end CutOverlaps.Dictionary.Transfer
