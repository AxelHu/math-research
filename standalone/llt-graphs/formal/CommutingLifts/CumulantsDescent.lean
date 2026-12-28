module
public import CommutingLifts.CumulantsRibbon

/-!
# Exactly one semistandard ribbon tuple for each ordinary filling
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

def lo (t : T) (j : ℕ) (e : j+1 < h t) : Box h := ⟨t,⟨j,Nat.lt_of_succ_lt e⟩⟩
def hi (t : T) (j : ℕ) (e : j+1 < h t) : Box h := ⟨t,⟨j+1,e⟩⟩

def desc (w : Box h → L) : Mask h where
  up t j := ∃ e : j+1 < h t, w (lo t j e) < w (hi t j e)
  bound _ _ e := e.choose

theorem desc_iff (w : Box h → L) (t : T) (j : ℕ) (e : j+1 < h t) :
    (desc w).up t j ↔ w (lo t j e) < w (hi t j e) :=
  ⟨fun ⟨_,he⟩ => he,fun he => ⟨e,he⟩⟩

namespace Mask

variable [LinearOrder T] [Fintype T] (m : Mask h)

@[simp] theorem content (t : T) (j : Fin (h t)) :
    m.skew.grid.ct (⟨t,j⟩ : Box h) = -(j.val : ℤ) := by
  refine (m.skew.content (⟨t,j⟩ : Box h)).trans ?_
  change m.y t j - (j.val : ℤ) - m.y t j = _
  omega

theorem pair (t : T) (j : ℕ) (e : j+1 < h t) :
    (m.skew.grid.Vert (hi t j e) (lo t j e) ↔ m.up t j) ∧
    (m.skew.grid.Horiz (hi t j e) (lo t j e) ↔ ¬ m.up t j) := by
  change ((m.skew.col _ = m.skew.col _ ∧ m.y t (j+1) = m.y t j + 1) ↔ _) ∧
    ((t = t ∧ m.skew.abscissa (m.skew.col (lo t j e)) =
      m.skew.abscissa (m.skew.col (hi t j e)) + 1 ∧ m.y t (j+1) = m.y t j) ↔ _)
  rw [Skew.col_iff, Skew.x_of, Skew.x_of]
  change (( (t = t ∧ m.x t (j+1) = m.x t j) ∧ m.y t (j+1) = m.y t j + 1) ↔ _) ∧
    ((t = t ∧ m.x t j = m.x t (j+1) + 1 ∧ m.y t (j+1) = m.y t j) ↔ _)
  unfold x
  by_cases p : m.up t j <;> simp [p,y]
  omega

theorem neighbors (a b : Box h)
    (ab : m.skew.grid.Vert a b ∨ m.skew.grid.Horiz a b) :
    ∃ (t : T) (j : ℕ) (e : j+1 < h t), a = hi t j e ∧ b = lo t j e := by
  have ht : a.1 = b.1 := ab.elim (fun hv => (m.skew.col_iff.mp hv.1).1) (fun hw => hw.1)
  have hc : m.skew.grid.ct b = m.skew.grid.ct a + 1 := by
    rcases ab with ⟨he,hv⟩ | ⟨_,he,hv⟩
    · unfold Grid.ct
      rw [he,hv]
      omega
    · unfold Grid.ct
      rw [he,hv]
      omega
  obtain ⟨t,i⟩ := a
  obtain ⟨s,j⟩ := b
  change t = s at ht
  subst s
  rw [m.content,m.content] at hc
  exact ⟨t,j.val,by omega,by unfold hi; congr; apply Fin.ext; dsimp; omega,rfl⟩

theorem valid (w : Box h → L) : m.skew.grid.Valid w ↔ desc w = m := by
  constructor
  · intro p
    apply Mask.ext
    intro t j
    by_cases e : j+1 < h t
    · rw [desc_iff w t j e]
      exact ⟨fun hw => by
        by_contra hn
        exact hw.not_ge (p.horiz _ _ ((m.pair t j e).2.mpr hn)),
        fun hu => p.vert _ _ ((m.pair t j e).1.mpr hu)⟩
    · exact iff_of_false (fun z => e ((desc w).bound t j z))
        (fun z => e (m.bound t j z))
  · intro p
    constructor
    · intro a b hab
      obtain ⟨t,j,e,rfl,rfl⟩ := m.neighbors a b (.inl hab)
      rw [← desc_iff w t j e,p]
      exact (m.pair t j e).1.mp hab
    · intro a b hab
      obtain ⟨t,j,e,rfl,rfl⟩ := m.neighbors a b (.inr hab)
      rw [← not_lt,← desc_iff w t j e,p]
      exact (m.pair t j e).2.mp hab

end Mask
end Ribbon

end Cumulants

end
end CommutingLifts
