module
public import CommutingLifts.CommonGraphsBlock

/-!
# Reading a one-block coefficient without symmetry or positivity assumptions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Block
open Net
variable {n a t k d : ℕ}

/-- The number of length-a binary words with k ones and d inversions. -/
def gauss : ℕ → ℕ → ℕ → ℕ
  | 0, k, d => if k = 0 then hit 0 d else 0
  | _+1, 0, d => hit 0 d
  | a+1, k+1, d => gauss a (k+1) d +
      if a-k ≤ d then gauss a k (d-(a-k)) else 0

/-- Besides the active block there are t singleton positions. -/
def padded (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, d => gauss a k d
  | _+1, 0, d => hit 0 d
  | t+1, k+1, d => padded a t (k+1) d + padded a t k d

@[simp] theorem zero (a d : ℕ) : gauss a 0 d = hit 0 d := by
  cases a <;> simp [gauss]

@[simp] theorem padded_zero (a t d : ℕ) : padded a t 0 d = hit 0 d := by
  cases t <;> simp [padded]

theorem read_all (S : Finset (Fin n)) (k d : ℕ) :
    histogram S S k d = gauss S.card k d := by
  induction S using Finset.induction_on_min generalizing k d with
  | empty =>
    cases k <;> simp [histogram,cost,gauss]
  | insert x S h ih =>
    have hx : x ∉ S := fun e => (h x e).false
    cases k with
    | zero => rw [empty,zero]
    | succ k =>
      rw [card_insert_of_notMem hx,gauss,insert_hist hx,← ih,← ih]
      congr 1
      · exact sum_congr rfl fun W hw => by rw [(cost_min h (mem_powersetCard.mp hw).1).1]
      unfold histogram
      by_cases hd : S.card-k ≤ d
      · rw [ite_eq_left hd]
        refine sum_congr rfl fun W hw => ?_
        obtain ⟨hs,hk⟩ := mem_powersetCard.mp hw
        rw [(cost_min h hs).2,hk]
        unfold hit
        split_ifs <;> omega
      rw [ite_eq_right hd]
      apply sum_eq_zero
      intro W hw
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp hw
      rw [(cost_min h hs).2,hk]
      exact ite_eq_right (by omega)

theorem read {S U : Finset (Fin n)} (h : U ⊆ S) (k d : ℕ) :
    histogram S U k d = padded U.card (S.card-U.card) k d := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    rcases eq_or_ne U S with e|e
    · subst U
      simp [read_all,padded]
    obtain ⟨x,hx,hy⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩)
    have hu : U ⊆ S.erase x :=
      fun z hz => mem_erase.mpr ⟨fun l => hy (l ▸ hz), h hz⟩
    have hs := card_le_card hu
    have he : S.card - U.card = ((S.erase x).card - U.card) + 1 := by
      rw [card_erase_of_mem hx] at hs ⊢
      have := card_pos.mpr ⟨x,hx⟩
      omega
    cases k with
    | zero => rw [empty,padded_zero]
    | succ k =>
      rw [he,padded,← ih _ (erase_ssubset hx) hu,← ih _ (erase_ssubset hx) hu]
      have hi := insert_hist (notMem_erase x S) U k d
      rw [insert_erase hx] at hi
      simpa only [cost_fixed hy,histogram] using hi

theorem coeff (U : Finset (Fin n)) (k d : ℕ) :
    (profile (complete n) (k+1) (keep U)).coeff d =
      (padded U.card (n-U.card) (k+1) d : ℤ) - padded U.card (n-U.card) k d := by
  rw [profile,ite_eq_right (Nat.succ_ne_zero k),coeff_sub,slice_read,slice_read,
    read (subset_univ _),read (subset_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

theorem main (n k d : ℕ) :
    (profile (complete n) (k+1) (one n)).coeff d =
      (gauss n (k+1) d : ℤ) - gauss n k d := by
  rw [show one n = keep univ by funext x;simp [one,keep],coeff]
  simp [padded]

end Block

end CommonGraphs

end
end CommutingLifts
