import MultiplicativeConvolutions.ActualSparseSpectrum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-! A bounded-radius cover from integer phases converts to a unit
interval cover with only a radius-dependent constant factor. -/
noncomputable section
namespace MultiplicativeConvolutions.SparseUnitIntervalCover
open Set Finset

theorem fixed_radius_unit_intervals {U : Set ℝ} (centers : Finset ℝ) {r : ℝ}
    (N : ℕ) (hN : r≤(N:ℝ))
    (hCover : ∀ x∈U,∃ y∈centers,|x-y|≤r) :
    ∃ starts : Finset ℝ,starts.card≤centers.card*(2*N+1) ∧
      ∀ x∈U,∃ y∈starts,x∈Set.Icc y (y+1) := by
  classical
  let J := Finset.Icc (-(N:ℤ)) N
  let F (z : ℝ×ℤ) := z.1+(z.2:ℝ)
  let starts := (centers.product J).image F
  have hJ : J.card≤2*N+1 := by unfold J; rw [Int.card_Icc]; omega
  refine ⟨starts, Finset.card_image_le.trans (by change (centers ×ˢ J).card≤_; rw [Finset.card_product]; exact Nat.mul_le_mul_left _ hJ),?_⟩
  intro x hx
  obtain ⟨y,hy,hDist⟩ := hCover x hx
  let k := ⌊x-y⌋
  have hBounds := abs_le.mp (hDist.trans hN)
  have hk₁ : -(N:ℤ)≤k := Int.le_floor.mpr (by exact_mod_cast hBounds.1)
  have hk₂ : k≤(N:ℤ) := by exact_mod_cast ((Int.floor_le (x-y)).trans hBounds.2)
  have hkJ : k∈J := Finset.mem_Icc.mpr ⟨hk₁,hk₂⟩
  refine ⟨F (y,k),Finset.mem_image.mpr ⟨(y,k),Finset.mem_product.mpr ⟨hy,hkJ⟩,rfl⟩,?_⟩
  refine ⟨?_,?_⟩
  · dsimp [F,k]
    linarith only [Int.floor_le (x-y)]
  · dsimp [F,k]
    linarith only [Int.lt_floor_add_one (x-y)]

end MultiplicativeConvolutions.SparseUnitIntervalCover
