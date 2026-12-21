import JointImages.Digits.Frames

/-!
# Exact image counts and recovering active digits

The same selected columns give both a coordinatewise exact count and
an identity isolating the free digits after freezing the other coordinates.
-/

open Finset
open scoped Classical
noncomputable section
namespace JointImages.Digits

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : I → E} {A : Finset ℝ}

def value (v : I → E) {A : Finset ℝ} (x : I → ↥A) : E := ∑ i, (x i : ℝ) • v i

def vectorOutputs (v : I → E) (A : Finset ℝ) : Finset E :=
  univ.image (value v (A := A))

namespace Frame

def row (F : Frame v) (j : ↥F.active) (i : I) : ℝ := F.read (v i) j

theorem read_value (F : Frame v) (x : I → ↥A) (j : ↥F.active) :
    F.read (value v x) j = ∑ i, F.row j i * (x i : ℝ) := by
  simp only [value, map_sum, map_smul, sum_apply, Pi.smul_apply, smul_eq_mul, row]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem decode_value (F : Frame v) (x : I → ↥A) :
    ∑ j : ↥F.active, F.read (value v x) j • v j = value v x := by
  simp only [value, map_sum, map_smul, sum_apply, Pi.smul_apply, sum_smul, smul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_sum, F.recover]

theorem exact_count (F : Frame v) {D : ℕ}
    (h : ∀ j : ↥F.active, (outputs (F.row j) A).card ≤ D) :
    (vectorOutputs v A).card ≤ D ^ imageRank v := by
  let T := fun j => outputs (F.row j) A
  let decode := fun z : ∀ j, ↥(T j) => ∑ j : ↥F.active, (z j : ℝ) • v j
  have hs : vectorOutputs v A ⊆ univ.image decode := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    have hx (j : ↥F.active) : F.read (value v x) j ∈ T j := by
      rw [F.read_value]
      exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
    exact mem_image.mpr ⟨fun j => ⟨_, hx j⟩, mem_univ _, F.decode_value x⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_pi]
  simp only [Fintype.card_coe]
  calc
    _ ≤ ∏ _j : ↥F.active, D := prod_le_prod' fun j _ => h j
    _ = _ := by simp [F.size]

theorem read_diff (F : Frame v) (x z : I → ↥A)
    (h : ∀ i ∉ F.active, x i = z i) (j : ↥F.active) :
    F.read (value v x) j - F.read (value v z) j = (x j : ℝ) - (z j : ℝ) := by
  rw [F.read_value, F.read_value, ← sum_sub_distrib, sum_eq_single j.val]
  · simp [row, F.dual]
  · intro i _ hij
    by_cases hi : i ∈ F.active
    · have hj : (⟨i, hi⟩ : ↥F.active) ≠ j := fun he => hij (congrArg Subtype.val he)
      have hz : F.row j i = 0 := (F.dual ⟨i, hi⟩ j).trans (if_neg hj)
      simp [hz]
    · rw [h i hi, sub_self]
  · simp

end Frame
end JointImages.Digits
