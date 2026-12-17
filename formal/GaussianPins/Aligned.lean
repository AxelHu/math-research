import GaussianPins.Banks

/-!
# The unrotated companion system

Translate both banks together to place every digit within 5m of the origin.
-/
noncomputable section
open Complex Set
namespace GaussianPins
variable {m : ℕ}

def flatBank (m : ℕ) (i : Fin 2) (j : Index m) : ℂ :=
  offset m i - 2*(m:ℂ) + grid m j

def flat (m : ℕ) (a : Fin (bankSize m)) : ℂ := flatBank m (unpack m a).1 (unpack m a).2

lemma flat_lattice (i : Fin 2) (j : Index m) : lattice (flatBank m i j) := by
  have ho : lattice (offset m i) := by
    by_cases e : i = 0
    · exact ⟨0,0,by simp [offset,e],by simp [offset,e]⟩
    exact ⟨5*m,0,by simp [offset,e],by simp [offset,e]⟩
  have h : lattice (2*(m:ℂ)) := ⟨2*m,0,by simp,by simp⟩
  exact (ho.sub h).add (grid_lattice m j)

lemma flat_bd (i : Fin 2) (j : Index m) : ‖flatBank m i j‖ ≤ 5*(m:ℝ) := by
  have ho : ‖offset m i - 2*(m:ℂ)‖ ≤ 3*(m:ℝ) := by
    unfold offset
    split
    · simp
      linarith [(show 0 ≤ (m:ℝ) by positivity)]
    rw [show 5*(m:ℂ) - 2*(m:ℂ) = 3*(m:ℂ) by ring]
    simp
  exact (norm_add_le _ _).trans (by linarith [grid_bound m j])

lemma flat_gap (hm : 1 ≤ (m:ℝ)) (a b : Fin (bankSize m)) (hne : a ≠ b) :
    1 ≤ dist (flat m a) (flat m b) := by
  have hs : unpack m a ≠ unpack m b := (unpack m).injective.ne hne
  unfold flat
  generalize unpack m a = x at *
  generalize unpack m b = y at *
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  simp only [Complex.dist_eq,flatBank]
  by_cases e : i = k
  · subst k
    have h : j ≠ l := fun hj => hs (by rw [hj])
    rw [add_sub_add_left_eq_sub]
    simpa [Complex.dist_eq] using grid_gap m j l h
  · have h : ‖offset m i - offset m k‖ = 5*(m:ℝ) := by
      have hx : i = 0 ∨ k = 0 := by omega
      rcases hx with rfl|rfl
      · simp [offset,Ne.symm e]
      · simp [offset,e]
    rw [add_sub_add_comm,sub_sub_sub_cancel_right]
    have hx := norm_sub_norm_le (offset m i - offset m k) (-(grid m j-grid m l))
    rw [sub_neg_eq_add,norm_neg,h] at hx
    linarith [norm_sub_le (grid m j) (grid m l),grid_bound m j,grid_bound m l]

end GaussianPins
