module
public import CommutingLifts.JetTopDeletion

/-!
# Recovering every balanced cut just from the row and the nilpotence equations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

variable {K : Type*} [AddCommGroup K] {r : ℕ}

def EvenRows (h : Shape r) : Prop := ∀ x y, h x ≤ h y + 1

lemma width_dichotomy {h : Shape r} (hb : EvenRows h) (m : ℕ) :
    columns h m = m*r ∨ columns h m = ∑ i, h i := by
  by_cases full : ∀ i, m ≤ h i
  · left
    simp [columns, fun i => min_eq_right (full i), Nat.mul_comm]
  · push Not at full
    obtain ⟨y, hy⟩ := full
    right
    apply sum_congr rfl
    intro i _
    exact min_eq_left ((hb i y).trans hy)

theorem row_estimate {I : Finset ℕ} {F : ArrayOf K}
    (nil : ∀ i ∈ I, lower i r F = 0)
    (row : ∀ d, 0 < d → elem I d F = 0) (m : ℕ)
    (s : Finset ℕ) (hs : s ⊆ I) (hm : s.card + m = I.card)
    (d : ℕ) (hd : m*r < d+m) :
    elem s d F = 0 := by
  induction m generalizing s d with
  | zero =>
    have e : s = I := eq_of_subset_of_card_le hs (by omega)
    rw [e]
    exact row d (by simpa using hd)
  | succ m ih =>
    obtain ⟨i, hi, his⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := I) (by omega)
    have he : (insert i s).card + m = I.card := by
      rw [card_insert_of_notMem his]
      omega
    by_cases hpos : 0 < r
    case neg =>
      have hv : F = 0 := by simpa [show r = 0 by omega] using nil i hi
      simp [hv]
    rw [Nat.succ_mul] at hd
    have hmr : m ≤ m*r := Nat.le_mul_of_pos_right m hpos
    have le : r ≤ d := by omega
    have high : ∀ j, d-r < j → elem (insert i s) j F = 0 :=
      fun j hj => ih _ (insert_subset hi hs) he j (by omega)
    rw [← Nat.sub_add_cancel le, cross s his F _ _ high, ← elem_lower,
        nil _ hi, elem_vanish]

theorem balanced_cut {I : Finset ℕ} {F : ArrayOf K} {h : Shape r}
    (hb : EvenRows h) (size : (∑ i, h i) = I.card)
    (nil : ∀ i ∈ I, lower i r F = 0)
    (row : ∀ d, 0 < d → elem I d F = 0) : Cut h I F := by
  intro s hs m hm d hd
  rcases width_dichotomy hb m with hc | hc
  · exact row_estimate nil row m s hs hm d (by omega)
  · exact elem_high s F (by omega)

end JetTop

end
end CommutingLifts
