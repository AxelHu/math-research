module
public import CommutingLifts.JetTopOperators

/-!
# Garsia–Procesi deletion with the precise row chosen by a power
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

variable {K : Type*} [AddCommGroup K] {r : ℕ}

/-- Elementary relations with arbitrary multiplier. The complement of s in I
has size m. Writing d+m avoids any truncated subtraction in the degree cut. -/
def Cut (h : Shape r) (I : Finset ℕ) (F : ArrayOf K) : Prop :=
  ∀ s ⊆ I, ∀ m, s.card + m = I.card → ∀ d, columns h m < d+m → elem s d F = 0

theorem cross (s : Finset ℕ) {i : ℕ} (hi : i ∉ s) (F : ArrayOf K) (d k : ℕ)
    (high : ∀ j, d < j → elem (insert i s) j F = 0) :
    elem s (d + k) F = 0 ↔ lower i k (elem s d F) = 0 := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    have van := high (d+1) (by omega)
    rw [elem_insert s hi] at van
    have e : elem s (d+1) F = -lower i 1 (elem s d F) :=
      eq_neg_of_add_eq_zero_left van
    rw [show d + (k+1) = d+1+k by omega, ih (d+1) (fun j hj => high j (by omega)),
        e, lower_add]
    have hneg : ∀ G : ArrayOf K, lower i k (-G) = -lower i k G := fun _ => rfl
    rw [hneg, neg_eq_zero]

lemma Cut.nil {h : Shape r} {I : Finset ℕ} {F : ArrayOf K}
    (hf : Cut h I F) {i : ℕ} (hi : i ∈ I) :
    lower i (tall h 0) F = 0 := by
  let s := I.erase i
  have e : insert i s = I := insert_erase hi
  have hs : s.card + 1 = I.card := card_erase_add_one hi
  have high : ∀ j, 0 < j → elem (insert i s) j F = 0 := by
    intro j hj
    rw [e]
    exact hf I (Subset.refl _) 0 rfl j (by simpa [columns_zero])
  rw [← elem_const s F, ← cross s (notMem_erase _ _) F 0 _ high]
  apply hf s (erase_subset i I) 1 hs
  have e1 : columns h 1 = tall h 0 := by simpa [columns_zero] using columns_step h 0
  rw [e1]
  omega

theorem Cut.delete {h : Shape r} {I : Finset ℕ} {F : ArrayOf K}
    (hf : Cut h I F) {i : ℕ} (hi : i ∈ I) (hh : Antitone h)
    (p k : Fin r) (he : h k = h p) (hp : 0 < h p)
    (van : lower i (k.val+1) F = 0) :
    Cut (trim h p) (I.erase i) (lower i k.val F) := by
  intro s hs m hm d hd
  have his : i ∉ s := fun hsi => notMem_erase _ _ (hs hsi)
  have hsub : s ⊆ I := hs.trans (erase_subset _ _)
  have hadd := card_erase_add_one hi
  have heq : (insert i s).card + m = I.card := by
    rw [card_insert_of_notMem his]
    omega
  have hcols := trim_columns h p hp m
  have hall := hf (insert i s) (insert_subset hi hsub) m heq
  rw [elem_lower]
  by_cases large : columns h m < d + m
  · cases d with
    | zero =>
      have hc := hall 0 large
      rw [elem_const] at hc
      simp [hc]
    | succ d =>
      have e := hall (d+1) large
      rw [elem_insert s his] at e
      replace e := congrArg (lower i k.val) e
      rw [lower_union, ← lower_add, ← elem_lower s d i (k.val+1), van, elem_vanish,
          add_zero, lower_vanish] at e
      exact e
  · have small : h p ≤ m := by split at hcols <;> omega
    have eqd : d + m = columns h m := by rw [ite_eq_left small] at hcols; omega
    rw [← cross s his F d _ (fun j hj => hall j (by omega))]
    apply hf s hsub (m+1) (by omega)
    rw [columns_step]
    have ht := tall_early h hh k m (he.trans_le small)
    omega

end JetTop

end
end CommutingLifts
