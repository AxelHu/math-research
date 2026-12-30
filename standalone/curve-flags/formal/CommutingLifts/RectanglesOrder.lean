module
public import CommutingLifts.RectanglesWeyl

/-!
# Ordering rectangle operators with the exact colength correction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

structure Tile where
  width : ℕ
  height : ℕ

def laterArea (a b : Tile) := b.width * min a.height b.height
def jointArea (a b : Tile) := min a.width b.width * min a.height b.height

def pairTotal (f : Tile → Tile → ℕ) : List Tile → ℕ
  | [] => 0
  | x :: xs => (xs.map (f x)).sum + pairTotal f xs

def inOrder (a b : Tile) := b.width ≤ a.width
def admissible (a b : Tile) := b.width ≤ a.width + 1

variable {M : Type*} [Monoid M] (s : M) (P : Tile → M)
    (central : ∀ x, Commute (P x) s)
    (exchange : ∀ x y, y.width = x.width + 1 →
        P x * P y = s ^ min x.height y.height * (P y * P x))

def act : List Tile → M
  | [] => 1
  | x :: xs => P x * act xs

include central exchange in
theorem insert_tile (x : Tile) (ys : List Tile) (hs : ys.Pairwise inOrder)
    (hl : ∀ y ∈ ys, admissible x y) :
    ∃ zs d, (x :: ys).Perm zs ∧ zs.Pairwise inOrder ∧
      (ys.map (laterArea x)).sum = (ys.map (jointArea x)).sum + d ∧
      P x * act P ys = s ^ d * act P zs := by
  induction ys with
  | nil => exact ⟨[x], 0, .refl _, by simp, by simp, by simp [act]⟩
  | cons y ys ih =>
    obtain ⟨ht, hy⟩ := List.pairwise_cons.mp hs
    by_cases h : y.width ≤ x.width
    · have hxy : ∀ a ∈ y :: ys, inOrder x a := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h
        · exact le_trans (ht a ha) h
      refine ⟨x :: y :: ys, 0, .refl _, List.pairwise_cons.mpr ⟨hxy, hs⟩, ?_, ?_⟩
      · have eq : (y :: ys).map (laterArea x) = (y :: ys).map (jointArea x) := by
          apply List.map_congr_left
          intro a ha
          simp [laterArea, jointArea, min_eq_right (show a.width ≤ x.width from hxy a ha)]
        rw [eq, Nat.add_zero]
      · simp [act]
    · have had : y.width ≤ x.width + 1 := hl y (by simp)
      have he : y.width = x.width + 1 := by omega
      obtain ⟨zs, d, hp, hz, ha, hv⟩ := ih hy (fun a h' => hl a (by simp [h']))
      refine ⟨y :: zs, min x.height y.height + d,
        (List.Perm.swap y x ys).trans (hp.cons y), List.pairwise_cons.mpr ⟨?_, hz⟩, ?_, ?_⟩
      · intro a ha'
        rcases List.mem_cons.mp (hp.mem_iff.mpr ha') with rfl | ha'
        · exact le_of_not_ge h
        · exact ht a ha'
      · simp only [List.map_cons, List.sum_cons, ha]
        have eq : laterArea x y = jointArea x y + min x.height y.height := by
          simp [laterArea, jointArea, he, Nat.add_mul]
        rw [eq]
        omega
      · rw [act, ← mul_assoc, exchange x y he, mul_assoc, mul_assoc, hv, ← mul_assoc (P y),
            ((central y).pow_right d).eq, mul_assoc (s ^ d), ← mul_assoc, ← pow_add, act]


include central exchange in
/-- Adjacent exchanges suffice and their total exponent is the precise area loss. -/
theorem order_tiles (xs : List Tile) (h : xs.Pairwise admissible) :
    ∃ zs d, xs.Perm zs ∧ zs.Pairwise inOrder ∧
      pairTotal laterArea xs = pairTotal jointArea xs + d ∧
      act P xs = s ^ d * act P zs := by
  induction xs with
  | nil => exact ⟨[], 0, .refl _, by simp, by simp [pairTotal], by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp h
    obtain ⟨ys, b, hp, hy, harea, hv⟩ := ih hs
    obtain ⟨zs, d, hp', hz, ha, hv'⟩ := insert_tile s P central exchange x ys hy
      (fun y h' => hx y (hp.mem_iff.mpr h'))
    refine ⟨zs, b + d, (hp.cons x).trans hp', hz, ?_, ?_⟩
    · rw [pairTotal, pairTotal, (hp.map (laterArea x)).sum_eq,
          (hp.map (jointArea x)).sum_eq, ha, harea]
      omega
    · rw [act, hv, ← mul_assoc, ((central x).pow_right b).eq,
          mul_assoc, hv', ← mul_assoc, ← pow_add]

end Rectangles

end
end CommutingLifts
