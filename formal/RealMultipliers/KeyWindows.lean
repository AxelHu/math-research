import RealMultipliers.Keys

/-! Exact simultaneous matching for any choice of active mask positions,
including sparse masks and a single active position. -/

noncomputable section
namespace RealMultipliers.Keys
open Rows Blocks Finset
variable {ι : Type*} {S : Finset ℕ} {ℓ i j t : ℕ}

theorem rail_agree {p q : ℕ → ι} (h : p t = q t) (ℓ : ℕ) :
    (rail ℓ p)[t]? = (rail ℓ q)[t]? := by
  unfold rail
  rw [List.getElem?_ofFn, List.getElem?_ofFn]
  split <;> simp [h]

theorem front_agree (R F G : ι) (x : Key S) (hi : i ≤ t) (ht : t < i+(ℓ+3)) :
    (front ℓ R F G false x)[t]? = (front ℓ R F G true (flip (ℓ+3) i x))[t]? := by
  unfold front
  by_cases h : t < (List.replicate (ℓ+3) R).length
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  rw [List.getElem?_append_right (Nat.le_of_not_lt h),
      List.getElem?_append_right (Nat.le_of_not_lt h), List.length_replicate]
  rw [List.length_replicate] at h
  by_cases hleft : t - (ℓ+3) < ℓ
  · rw [List.getElem?_append_left (by simpa using hleft),
        List.getElem?_append_left (by simpa using hleft)]
    exact rail_agree (left_fixed _ _ _ (by omega)) _
  rw [List.getElem?_append_right
      (show (rail ℓ (left R F x)).length ≤ _ by simpa using Nat.le_of_not_lt hleft),
    List.getElem?_append_right (show (rail ℓ (left R F (flip (ℓ+3) i x))).length ≤ _
      by simpa using Nat.le_of_not_lt hleft), rail_len,
    rail_len, center_fixed R F G x (ℓ+3) i]
  by_cases hmid : t - (ℓ+3) - ℓ < 3
  · rw [List.getElem?_append_left (by simpa using hmid),
        List.getElem?_append_left (by simpa using hmid)]
  rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hmid),
      List.getElem?_append_right (by simpa using Nat.le_of_not_lt hmid), center_len]
  exact rail_agree (right_fixed _ _ _ (by omega)) _

theorem window_agree (R F G : ι) (D : List ι) (x : Key S) (i : ℕ) (hj : j ≤ ℓ+3) :
    ((front ℓ R F G false x ++ D).drop i).take j =
      ((front ℓ R F G true (flip (ℓ+3) i x) ++ D).drop i).take j := by
  apply List.ext_getElem?
  intro b
  rw [List.getElem?_take, List.getElem?_take]
  by_cases hb : b < j
  · rw [if_pos hb, if_pos hb, List.getElem?_drop, List.getElem?_drop]
    by_cases h : i+b < 3*ℓ+6
    · rw [List.getElem?_append_left (by simpa using h),
          List.getElem?_append_left (by simpa using h)]
      exact front_agree R F G x (by omega) (by omega)
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt h),
          List.getElem?_append_right (by simpa using Nat.le_of_not_lt h),
          front_len, front_len]
  · rw [if_neg hb, if_neg hb]

/-- Each slot includes half of the guard on either side. Consecutive slots
therefore have 2k identical letters between their variable parts. -/
def batch (R F G : ι) (ℓ : ℕ) (S : Finset ℕ) (e : Bool) : List ι :=
  row (front ℓ R F G e) (List.replicate (ℓ+3) R) (univ : Finset (Key S)).toList

theorem batch_matched (R F G : ι) (ℓ : ℕ) (S : Finset ℕ) :
    Matched (ℓ+3) (batch R F G ℓ S false) (batch R F G ℓ S true) := by
  apply row_matched (N := 3*ℓ+6)
  · intro x; exact front_len _ _ _ _ _ _
  · intro x; exact front_len _ _ _ _ _ _
  · intro x; rw [front_prefix, front_prefix]
  · simp
  intro j hj i _
  exact ⟨relabel S (ℓ+3) i, fun x => window_agree R F G _ x i hj⟩

theorem keys_size (S : Finset ℕ) : (univ : Finset (Key S)).toList.length = 2 * 2^S.card := by
  simp [Key]

theorem batch_length (R F G : ι) (ℓ : ℕ) (S : Finset ℕ) (e : Bool) :
    (batch R F G ℓ S e).length = (4*ℓ+9) * (2 * 2^S.card) := by
  unfold batch
  rw [row_length (N := 3*ℓ+6) (by intro x; simp), List.length_replicate, keys_size]
  congr 1
  omega

theorem batch_swaps (R F G : ι) (ℓ : ℕ) (S : Finset ℕ) :
    Swaps (2 * 2^S.card) (batch R F G ℓ S false) (batch R F G ℓ S true) := by
  unfold batch
  rw [← keys_size S]
  exact row_swaps (fun x => front_step R F G x ℓ) _ _

end RealMultipliers.Keys
