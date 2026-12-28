module
public import CommutingLifts.CollisionsRectBranch

/-!
# Horizontal strips and rotation of complements in a fixed rectangle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


/-- Row lengths, bounded by a fixed rectangle. A horizontal-strip step
automatically forces both endpoints to be partitions. -/
abbrev Shape (b c : ℕ) := Fin b → Fin (c+1)

def area (u : Shape b c) := ∑ i, (u i).val
def full (b c : ℕ) : Shape b c := fun _ => Fin.last c

def Step (u v : Shape b c) := u ≤ v ∧ ∀ i j, i < j → v j ≤ u i

def flipShape (u : Shape b c) : Shape b c := fun i => (u i.rev).rev

variable (u v : Shape b c)

theorem flip_flip : flipShape (flipShape u) = u := by
  funext i
  simp [flipShape]

def turn (b c : ℕ) : Perm (Shape b c) := ⟨flipShape,flipShape,flip_flip,flip_flip⟩

@[simp] theorem flip_full : flipShape (full b c) = 0 := by
  funext i
  simp [flipShape,full]

@[simp] theorem flip_zero : flipShape (0 : Shape b c) = full b c := by
  funext i
  simp [flipShape,full]

theorem mirror (h : Step u v) : Step (flipShape v) (flipShape u) :=
  ⟨fun _ => Fin.rev_le_rev.mpr (h.1 _),fun _ _ hij =>
    Fin.rev_le_rev.mpr (h.2 _ _ (Fin.rev_lt_rev.mpr hij))⟩

theorem mirror_iff : Step (flipShape v) (flipShape u) ↔ Step u v := by
  refine ⟨fun h => ?_,mirror u v⟩
  simpa only [flip_flip] using mirror _ _ h

theorem flip_area : area (flipShape u) + area u = b * c := by
  rw [area,area]
  conv_rhs => rw [← Fintype.card_fin b,← Finset.card_univ,← smul_eq_mul,← sum_const]
  conv_lhs => rhs; rw [← Equiv.sum_comp Fin.revPerm (fun i => (u i).val)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [flipShape,Fin.revPerm_apply,Fin.val_rev]
  omega

theorem flip_gap : area (flipShape u) - area (flipShape v) = area v - area u := by
  have := flip_area u
  have := flip_area v
  omega

variable {u v}

theorem Step.upper (h : Step u v) : Antitone v := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|e
  · exact le_rfl
  exact (h.2 i j e).trans (h.1 i)

theorem Step.lower (h : Step u v) : Antitone u := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|e
  · exact le_rfl
  exact (h.1 j).trans (h.2 i j e)

theorem Step.bound (h : Step u v) : area v - area u ≤ c := by
  cases b with
  | zero => simp [area]
  | succ b =>
    have hm : (∑ i : Fin b, (v i.succ).val) ≤ ∑ i : Fin b, (u i.castSucc).val :=
      sum_le_sum (fun i _ => h.2 i.castSucc i.succ Fin.castSucc_lt_succ)
    rw [area,area,Fin.sum_univ_succ (fun i => (v i).val),
      Fin.sum_univ_castSucc (fun i => (u i).val)]
    omega

end Rect

end Collisions

end
end CommutingLifts
