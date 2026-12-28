module
public import CommutingLifts.CumulantsRestrictions

/-!
# The only possible cohomology degree and nilpotence of all coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions

variable {s : ℕ}

def blocks (p : Part s) : ℕ := by
  classical
  exact Fintype.card (Quotient p)

theorem block_drop (p q : Part s) (h : p < q) : blocks q < blocks p := by
  classical
  let f : Quotient p → Quotient q := Quotient.map id (fun _ _ he => h.le he)
  apply Fintype.card_lt_of_surjective_not_injective f
  · intro y
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
    exact ⟨Quotient.mk p a, rfl⟩
  · intro hf
    apply h.not_ge
    intro a b hab
    apply Quotient.exact (s := p)
    apply hf
    exact Quotient.sound (s := q) hab

theorem length_bound (l : List (Part s)) (hl : l.Pairwise (· < ·))
    (d : ℕ) (hd : ∀ a ∈ l, blocks a ≤ d) : l.length ≤ d := by
  induction l generalizing d with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have hpos : 0 < blocks a := by
      classical
      let : Nonempty (Quotient a) := ⟨Quotient.mk a none⟩
      exact Fintype.card_pos
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hl
    have h := ih htail (blocks a - 1) (by
      intro b hb
      have := block_drop _ _ (ha b hb)
      omega)
    have had := hd _ List.mem_cons_self
    rw [List.length_cons]
    omega

theorem chains_end {n : ℕ} {l : List (Part s)} (h : Chains.Good n l) : n ≤ s+1 := by
  classical
  rw [← h.1]
  apply length_bound l h.2.1
  intro a _
  have hlo := Fintype.card_quotient_le a
  rw [Fintype.card_option, Fintype.card_fin] at hlo
  exact hlo

namespace System

variable {K I : Type*} [CommRing K] [IsDomain K] [LinearOrder I] [Fintype I]
  (F : System K s I)

theorem above_top (i : ℕ) (hi : s < i) (v : F.diagram.Vec (i+1)) : v = 0 := by
  apply F.diagram.ext
  intro l hl
  have := chains_end hl
  omega

theorem outside_top (i : ℕ) (hi : i ≠ s)
    (v : F.diagram.Vec (i+1)) (hv : F.diagram.boundary (i+1) v = 0) :
    ∃ u, v = F.diagram.boundary i u := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact F.exact _ h v hv
  · exact ⟨0, by rw [map_zero]; exact F.above_top _ h v⟩

theorem nilpotent (i : Fin s) :
    ∃ n : ℕ, F.diagram.complex.Killed (MvPolynomial.X i ^ n) :=
  F.diagram.complex.cut_powers (y := Coordinate.color) (z := none) rfl
    (F.diagram.support_of_meet F.certificate) (some i)

end System
end Restrictions

end Cumulants

end
end CommutingLifts
