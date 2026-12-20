import AtomicProfiles.Digits

/-! A left shift modulo the period, with the wrap recorded as a carry. -/

namespace AtomicProfiles
open Finset

def advance (n i : ℕ) := if i = n-1 then 0 else i+1

def rotate (n : ℕ) (s : Finset ℕ) := s.image (advance n)

def carry (n : ℕ) (s : Finset ℕ) : ℕ := if n-1 ∈ s then 1 else 0

variable {n b k : ℕ} {s : Finset ℕ}

lemma advance_injective (n : ℕ) : Function.Injective (advance n) := by
  intro i j he
  unfold advance at he
  split_ifs at he <;> omega

lemma rotate_word (hs : s ∈ (range n).powersetCard k) :
    rotate n s ∈ (range n).powersetCard k := by
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  refine mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have := mem_range.mp (hsub hi)
    apply mem_range.mpr
    unfold advance
    split <;> omega
  · rw [rotate, card_image_of_injective _ (advance_injective n), hc]

lemma rotate_injective (n : ℕ) : Function.Injective (rotate n) :=
  image_injective (advance_injective n)

lemma shift_numeral (hb : 2 ≤ b) (hs : s ⊆ range n) :
    b * numeral b s = numeral b (rotate n s) + carry n s * (b^n-1) := by
  have h₁ : 1 ≤ b^n := one_le_pow₀ (by omega)
  calc
    _ = ∑ i ∈ s, (b ^ advance n i + if i = n-1 then b^n-1 else 0) := by
      rw [numeral, mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp (hs hi)
      rw [← pow_succ']
      unfold advance
      split_ifs
      · rw [show i+1 = n by omega, pow_zero]
        omega
      · rw [add_zero]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', numeral, rotate, sum_image (advance_injective n).injOn]
      unfold carry
      split <;> simp

lemma count_carries (hn : 0 < n) (hk : 0 < k) :
    n * (∑ s ∈ (range n).powersetCard k, carry n s) = n.choose k * k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      let v := (range n).powersetCard (k+1)
      let u := (range n).powersetCard k
      have havoids {j : ℕ} {s : Finset ℕ} (hs : s ∈ (range n).powersetCard j) :
          n ∉ s := fun h => notMem_range_self ((mem_powersetCard.mp hs).1 h)
      have hd : Disjoint v (u.image (insert n)) := by
        apply disjoint_left.mpr
        intro s hs hs'
        obtain ⟨t, _, rfl⟩ := mem_image.mp hs'
        exact havoids hs (mem_insert_self _ _)
      have hinj : Set.InjOn (fun s : Finset ℕ => insert n s) (u : Set (Finset ℕ)) := by
        intro s hs t ht he
        simpa only [erase_insert (havoids hs), erase_insert (havoids ht)] using
          congrArg (fun a : Finset ℕ => a.erase n) he
      rw [range_add_one, powersetCard_succ_insert notMem_range_self, sum_union hd,
        sum_eq_zero (fun s hs => by simp [carry, havoids hs]), zero_add,
        sum_image hinj]
      simp only [carry, Nat.succ_sub_one, mem_insert, true_or, if_true, sum_const,
        u, card_powersetCard, card_range, smul_eq_mul, mul_one]
      exact Nat.add_one_mul_choose_eq n k

end AtomicProfiles
