import FiniteHeightGrids.Preserve

/-!
The physical columns may take level zero for free. Each selected column
replaces the chosen level by two levels. Opposite signs allow a single
common level to be split without introducing extra common heights.
-/

noncomputable section
namespace FiniteHeightGrids

open scoped Classical

variable {R I : Type*} {v t : ℝ} {A : Finset ℝ} {h : R → I → ℝ} {d : I → ℝ}

def replaceLevel (A : Finset ℝ) (v t : ℝ) :=
  insert ((1+t)*v) (insert ((1-t)*v) (A.erase v))

def mask (h : R → I → ℝ) (d : I → ℝ) (v : ℝ) (r : R) (i : I) :=
  if h r i = v then d i else 0

def alphabet (A : I → Finset ℝ) (d : I → ℝ) (v t : ℝ) (i : I) :=
  if d i = 0 then A i else replaceLevel (A i) v t

theorem replacement_count (hv : v ∈ A) (t : ℝ) :
    (replaceLevel A v t).card ≤ A.card + 1 := by
  have h₁ := Finset.card_insert_le ((1+t)*v) (insert ((1-t)*v) (A.erase v))
  have h₂ := Finset.card_insert_le ((1-t)*v) (A.erase v)
  have h₃ := Finset.card_erase_add_one hv
  unfold replaceLevel
  omega

theorem mask_bounds (h : R → I → ℝ) (v : ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = -1)
    (r : R) (i : I) : mask h d v r i ∈ Set.Icc (-1:ℝ) 1 := by
  unfold mask
  split
  · rcases hd i with hi|hi|hi <;> rw [hi] <;> norm_num
  · norm_num

theorem mask_coverage {A : I → Finset ℝ} (t v : ℝ)
    (hc : ∀ r i, h r i = 0 ∨ h r i ∈ A i)
    (hd : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = -1) (u : R × Bool) (i : I) :
    newLevels h (mask h d v) t u i = 0 ∨
      newLevels h (mask h d v) t u i ∈ alphabet A d v t i := by
  obtain ⟨r,z⟩ := u
  rcases hc r i with hz|ha
  · left
    simp [newLevels,hz]
  right
  by_cases hd0 : d i = 0
  · simpa [newLevels,mask,hd0,scale,alphabet] using ha
  rw [alphabet,if_neg hd0,replaceLevel,Finset.mem_insert,Finset.mem_insert,Finset.mem_erase]
  by_cases he : h r i = v
  · rcases (hd i).resolve_left hd0 with hp|hm
    · cases z
      · right; left
        simp only [newLevels,mask,hp,he,scale,if_true,if_false,Bool.false_eq_true]
        ring
      · left
        simp only [newLevels,mask,hp,he,scale,if_true]
        ring
    · cases z
      · left
        simp only [newLevels,mask,hm,he,scale,if_true,if_false,Bool.false_eq_true]
        ring
      · right; left
        simp only [newLevels,mask,hm,he,scale,if_true]
        ring
  · right; right
    simpa [newLevels,mask,he,scale] using And.intro he ha

end FiniteHeightGrids
