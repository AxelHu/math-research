import BooleanLayers.Rearrange

/-! Discrete attainability. Whole atoms tied at the terminal level can
change the selected mass only by an integer multiple of the common mass. -/

noncomputable section
namespace BooleanLayers

open Finset

def SameResidue (d x y : ℝ) : Prop :=
  ∃ a b : ℕ, x + a*d = y + b*d

namespace SameResidue

variable {d x y x' y' : ℝ}

theorem refl (d x : ℝ) : SameResidue d x x := ⟨0,0,rfl⟩

theorem add (h : SameResidue d x y) (h' : SameResidue d x' y') :
    SameResidue d (x+x') (y+y') := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨a',b',e'⟩ := h'
  refine ⟨a+a',b+b',?_⟩
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [e,e']

theorem sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i, SameResidue d (f i) (g i)) :
    SameResidue d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using refl d 0
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem gap (h : SameResidue d x y) (hd : 0 < d) (hlt : y < x) : y+d ≤ x := by
  obtain ⟨a,b,e⟩ := h
  have hab : (a:ℝ) < (b:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hlt,e]
  have hnat : a < b := by exact_mod_cast hab
  have h₁ : (a:ℝ) + 1 ≤ b := by exact_mod_cast hnat
  linarith only [e,mul_le_mul_of_nonneg_right h₁ hd.le]

end SameResidue

namespace Table

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {A : Finset ι} {i : ι}

theorem tied_residue (ha : A.Nonempty) (hl : T.before i ≤ T.size A)
    (hu : T.size A ≤ T.ending i) (he : T.delta A = T.risk (T.size A)) :
    SameResidue (T.p i) (T.size A) (T.before i) := by
  rw [← T.split_selected] at he
  unfold size before
  apply SameResidue.sum
  intro j
  by_cases h : T.p j = T.p i
  · unfold selected
    rw [h]
    by_cases hj : j ∈ A <;> by_cases hk : j < i
    · rw [if_pos hj,if_pos hk]
      exact SameResidue.refl _ _
    · rw [if_pos hj,if_neg hk]
      exact ⟨0,1,by simp⟩
    · rw [if_neg hj,if_pos hk]
      exact ⟨1,0,by simp⟩
    · rw [if_neg hj,if_neg hk]
      exact SameResidue.refl _ _
  · have hne : j ≠ i := by rintro rfl; exact h rfl
    have hx := T.optimal_rows (T.size_pos ha) hl hu (T.feasible_selected A) he j h
    rw [hx,T.fill_formula hl hu,if_neg hne,add_zero]
    exact SameResidue.refl _ _

theorem deterministic_endpoint (ha : A.Nonempty) (he : T.delta A = T.risk (T.size A)) :
    ∃ i, T.size A = T.ending i := by
  obtain ⟨i,hl,hu⟩ := T.straddling (T.size_pos ha) (T.size_le A)
  have h := T.tied_residue ha hl.le hu he
  exact ⟨i,le_antisymm hu (h.gap (T.pos i) hl)⟩

end Table
end BooleanLayers
