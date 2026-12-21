import ExposureLength.PairLaw

/-! Deletion in a cone with a prescribed linear subspace. A
pivot always costs one dimension. Loss of an additional column
will be charged to the smaller subspace W. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

def Private (F : ι → E →ₗ[ℝ] ℝ) (S : Finset ι) (C : Set E) (i : ι) (x : E) :=
  x ∈ C ∧ 0 < F i x ∧ ∀ j ∈ S, j ≠ i → F j x ≤ 0

structure Budget (C : Set E) (S : Finset ι) (U D W : Submodule ℝ E)
    (F : ι → E →ₗ[ℝ] ℝ) (h : E →ₗ[ℝ] ℝ) (r : ℕ) : Prop where
  ops : PositiveOperations C
  inside : ∀ x ∈ C, x ∈ D
  ud : U ≤ D
  uw : U ≤ W
  hit : ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 < t → x + t • y ∈ U → y ∈ W
  positive : ∀ x ∈ C, 0 ≤ h x
  zero : ∀ x ∈ U, h x = 0
  vanish : ∀ i ∈ S, ∀ x ∈ U, F i x = 0
  kernel : ∀ x ∈ C, (∀ i ∈ S, F i x ≤ 0) → x ∈ U
  points : ∀ i ∈ S, ∃ x, Private F S C i x
  slack : r ≤ 1
  reserve : r = 1 → ∃ x ∈ D, 0 < h x ∧ ∀ i ∈ S, F i x ≤ 0

def pivotRate (F : ι → E →ₗ[ℝ] ℝ) (p : ι) (v x : E) := -F p x / F p v

def pivotMove (F : ι → E →ₗ[ℝ] ℝ) (p : ι) (v x : E) :=
  x + pivotRate F p v x • v

theorem pivotRate_nonneg {v : E} (hp : Private F S C p v) (hx : F p x ≤ 0) :
    0 ≤ pivotRate F p v x := div_nonneg (neg_nonneg.mpr hx) hp.2.1.le

theorem pivotMove_zero {v : E} (hp : Private F S C p v) (x : E) :
    F p (pivotMove F p v x) = 0 := by
  unfold pivotMove pivotRate
  rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.2.1.ne',add_neg_cancel]

theorem pivotMove_le {v : E} (hp : Private F S C p v) (hx : F p x ≤ 0)
    (hj : j ∈ S) (hj' : F j x ≤ 0) : F j (pivotMove F p v x) ≤ 0 := by
  by_cases e : j = p
  · subst j
    exact (pivotMove_zero hp x).le
  unfold pivotMove
  rw [map_add,map_smul,smul_eq_mul]
  exact add_nonpos hj' (mul_nonpos_of_nonneg_of_nonpos (pivotRate_nonneg hp hx) (hp.2.2 j hj e))

theorem Budget.reserve_step (b : Budget C S U D W F h r)
    {v : E} (hp : Private F S C p v) (hs : p ∈ S) (ht : T ⊆ S) (hr : r = 1) :
    ∃ x ∈ D ⊓ (F p).ker, 0 < h x ∧ ∀ i ∈ T, F i x ≤ 0 := by
  obtain ⟨x,hx,hpos,hneg⟩ := b.reserve hr
  refine ⟨pivotMove F p v x,⟨D.add_mem hx (D.smul_mem _ (b.inside _ hp.1)),
    LinearMap.mem_ker.mpr (pivotMove_zero hp _)⟩,?_,?_⟩
  · unfold pivotMove
    rw [map_add,map_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg hpos
      (mul_nonneg (pivotRate_nonneg hp (hneg _ hs)) (b.positive _ hp.1))
  exact fun i hi => pivotMove_le hp (hneg _ hs) (ht hi) (hneg _ (ht hi))

end TangentChains.Deletion
