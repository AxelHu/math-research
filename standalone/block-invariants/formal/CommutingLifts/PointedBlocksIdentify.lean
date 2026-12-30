module
public import CommutingLifts.PointedBlocksOddWindow

/-!
# Recovery of the field size and the full multiset of cyclic heights
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Recovery

open Series

/-- The two observed exponents include the same positive power factor c. -/
theorem field_size (q c : ℕ) (hq : 1 < q) (hc : 0 < c) :
    (q ^ 2 - 1) * c / ((q - 1) * c) - 1 = q := by
  have hq' : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, pow_two, add_comm (q * q), add_comm q 1]
    omega
  rw [hq', mul_assoc, Nat.mul_div_left _ (Nat.mul_pos (by omega) hc)]
  omega

theorem field_unique {q s a b : ℕ} (hq : 1 < q) (hs : 1 < s) (ha : 0 < a) (hb : 0 < b)
    (h₁ : (q - 1) * a = (s - 1) * b)
    (h₃ : (q ^ 2 - 1) * a = (s ^ 2 - 1) * b) : q = s ∧ a = b := by
  have he : q = s := by
    have h := field_size q a hq ha
    rw [h₃, h₁, field_size s b hs hb] at h
    exact h.symm
  subst s
  exact ⟨rfl, Nat.mul_left_cancel (by omega) h₁⟩

def height (α : Multiset ℕ) (j : ℕ) := (α.filter (LE.le j)).card

theorem diff (α : Multiset ℕ) (j : ℕ) :
    height α j = α.count j + height α (j + 1) := by
  induction α using Multiset.induction_on with
  | empty => simp [height]
  | @cons h t ih =>
    unfold height at *
    rcases lt_trichotomy h j with hl | he | hg
    · simp only [Multiset.filter_cons_of_neg t (show ¬j ≤ h by omega),
        Multiset.filter_cons_of_neg t (show ¬j + 1 ≤ h by omega),
        Multiset.count_cons_of_ne (by omega : j ≠ h), ih]
    · subst h
      simp only [Multiset.filter_cons_of_pos t (le_refl j),
        Multiset.filter_cons_of_neg t (show ¬j + 1 ≤ j by omega),
        Multiset.card_cons, Multiset.count_cons_self]
      omega
    · simp only [Multiset.filter_cons_of_pos t (show j ≤ h by omega),
        Multiset.filter_cons_of_pos t (show j + 1 ≤ h by omega),
        Multiset.card_cons, Multiset.count_cons_of_ne (by omega : j ≠ h)]
      omega

variable {K : Type*} [Field K] [CharZero K] {m R : ℕ}

/-- A layer of rank r. This includes the zero layer, without requiring a positive
leading term there. -/
def Represents (m r : ℕ) (s : PowerSeries K) (b : K) : Prop :=
  Model m r s ((2 : K) ^ (r - 2) * (m : K) ^ (r + 1) * b) ∧ (0 < r → b ≠ 0)

theorem layer {r t : ℕ} {s u : PowerSeries K} {a b : K} (hm : 0 < m)
    (hs : Represents m r s a) (hu : Represents m t u b)
    (hr : r ≤ R) (ht : t ≤ R) (h : agrees s u ((R + 1) * m)) :
    r = t ∧ a = b := by
  have h₀ (j : ℕ) : (2 : K) ^ (j - 2) * (m : K) ^ (j + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))
  have hw := Nat.mul_le_mul_right m (Nat.succ_le_succ (max_le hr ht))
  have he := Series.identity hs.1 hu.1 (le_max_left r t) (le_max_right r t)
    (fun j hj => h j (hj.trans_le hw))
  rcases lt_trichotomy r t with hlt | heq | hgt
  · rw [max_eq_right hlt.le, ite_eq_right hlt.ne, ite_eq_left rfl] at he
    exact (mul_ne_zero (h₀ t) (hu.2 (by omega)) he.symm).elim
  · subst t
    simp only [max_self] at he
    exact ⟨rfl, mul_left_cancel₀ (h₀ r) he⟩
  · rw [max_eq_left hgt.le, ite_eq_left rfl, ite_eq_right hgt.ne] at he
    exact (mul_ne_zero (h₀ r) (hs.2 (by omega)) he).elim

/-- The sample consists of the layers of just (R + 1)m finite groups.
The index j starts at one. -/
theorem recover (hm : 0 < m)
    (α β : Multiset ℕ) (hα : 0 ∉ α) (hβ : 0 ∉ β)
    (rα : α.card ≤ R) (rβ : β.card ≤ R)
    (s u : ℕ → PowerSeries K) (a b : ℕ → K)
    (hs : ∀ j > 0, Represents m (height α j) (s j) (a j))
    (hu : ∀ j > 0, Represents m (height β j) (u j) (b j))
    (h : ∀ j > 0, agrees (s j) (u j) ((R + 1) * m)) :
    α = β ∧ ∀ j > 0, a j = b j := by
  have hl (j : ℕ) (hj : 0 < j) : height α j = height β j ∧ a j = b j :=
    layer hm (hs j hj) (hu j hj)
      ((Multiset.card_le_card (Multiset.filter_le ..)).trans rα) ((Multiset.card_le_card (Multiset.filter_le ..)).trans rβ) (h j hj)
  refine ⟨Multiset.ext.mpr fun j => ?_, fun j hj => (hl j hj).2⟩
  rcases Nat.eq_zero_or_pos j with he | hj
  · subst j
    rw [Multiset.count_eq_zero.mpr hα, Multiset.count_eq_zero.mpr hβ]
  · have ht := (hl j hj).1
    rw [diff, diff β, (hl (j+1) (by omega)).1] at ht
    exact Nat.add_right_cancel ht

theorem inertial_order {a b : ℕ} {c : K} (hc : c ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (he : c / (a : K) = c / (b : K)) : a = b := by
  have h := (div_eq_div_iff (Nat.cast_ne_zero.mpr ha.ne')
    (Nat.cast_ne_zero.mpr hb.ne')).mp he
  exact Nat.cast_injective (mul_left_cancel₀ hc h.symm)

end Recovery

end PointedBlocks

end
end CommutingLifts
