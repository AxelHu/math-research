module
public import CommutingLifts.CumulantsPartialRows

/-!
# Uniqueness of the column order from the row lengths, including empty shapes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Input
open Finset Restrictions ColorTable
open scoped Classical
variable {s H n : ℕ}

def conjugate (r : Fin H → ℕ) (i : Fin (univ.sup r)) :=
  #{j | i.val < r j}

variable {T : Type*} [LinearOrder T] [Fintype T] (h : T → ℕ)
    (r : Fin H → ℕ) (hr : ∀ i : Fin H, r i = ∑ x, if i.val < h x then 1 else 0)

include hr in
omit [LinearOrder T] in
theorem width_eq (hp : ∀ t, 0 < h t) (hb : ∀ t, h t ≤ H) :
    Fintype.card T = univ.sup r := by
  apply le_antisymm
  · by_cases e : Nonempty T
    · let t := Classical.choice e
      let z : Fin H := ⟨0,(hp t).trans_le (hb t)⟩
      apply le_trans _ (le_sup (f := r) (mem_univ z))
      rw [hr]
      simp [z,hp]
    · have := not_nonempty_iff.mp e
      simp
  · apply Finset.sup_le
    intro i _
    rw [hr,← card_filter]
    exact (card_filter_le _ _).trans_eq card_univ

include hr in
theorem rows_sorted (hs : Antitone h) (e : Fin (univ.sup r) ≃o T)
    (i : Fin (univ.sup r)) (j : Fin H) :
    i.val < r j ↔ j.val < h (e i) := by
  have he : r j = #{k | j.val < h (e k)} := by
    rw [hr,card_filter]
    exact (Equiv.sum_comp e.toEquiv (fun x => if j.val < h x then 1 else 0)).symm
  rw [he]
  constructor
  · intro hi
    by_contra! h'
    have hx : #{k | j.val < h (e k)} ≤ #(Iio i) := by
      apply card_le_card
      intro k hk
      exact mem_Iio.mpr (lt_of_not_ge fun hik => (mem_filter.mp hk).2.not_ge
        ((hs (e.monotone hik)).trans h'))
    rw [Fin.card_Iio] at hx
    omega
  · intro h'
    have hx : #(Iic i) ≤ #{k | j.val < h (e k)} := by
      apply card_le_card
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _,h'.trans_le (hs (e.monotone (mem_Iic.mp hk)))⟩
    rw [Fin.card_Iic] at hx
    omega

include hr in
theorem sorted_iso (hp : ∀ t, 0 < h t) (hb : ∀ t, h t ≤ H) (hs : Antitone h) :
    ∃ e : Fin (univ.sup r) ≃o T, conjugate r = h ∘ e := by
  let e := Fintype.orderIsoFinOfCardEq T (width_eq h r hr hp hb)
  refine ⟨e,funext fun i => ?_⟩
  rw [conjugate,card_filter]
  simp only [rows_sorted h r hr hs e]
  exact count_slots _ _ (hb (e i))

end Input

end Cumulants

end
end CommutingLifts
