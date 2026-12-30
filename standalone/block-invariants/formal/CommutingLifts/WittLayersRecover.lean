module
public import CommutingLifts.WittLayersSample

/-!
# Triangular recovery from finitely many odd observations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Sample

variable {P Q x y : ℕ} {l m : List ℕ}

theorem cons_small (hu : 0 < Q) (hP : Q ≤ P)
    (hx : eligible Q P x) (hy : eligible Q P y)
    (hl : ∀ q ∈ l, eligible Q P q) (hxy : y ≤ x) :
    reading P (y :: l) x = reading P l x + if y = x then 1 else 0 := by
  have hy0 : 0 < y := lt_trans Nat.zero_lt_one hy.1
  have h1 : 1 ∈ slots P y := by
    simp [slots, hy.2.2, hy0]
  have hmin : P / x ≤ P / y := Nat.div_le_div_left hxy hy0
  unfold reading
  rw [tally, ← add_sum_erase _ _ (zero_slot P y)]
  congr 1
  · simp [inc, cost]
  rw [sum_eq_single_of_mem 1 (mem_erase.mpr ⟨one_ne_zero, h1⟩)]
  · rw [no_cost hu hP hl]
    · by_cases he : y = x
      · subst y
        simp [inc, cost, odd]
      · have hlower := separation hu hP hy.2.1 hx.2.1 hy0 (lt_of_le_of_ne hxy he)
        simp [cost, odd, hlower, he]
    · intro s d hd
      have : P / x < d + cost P y 1 := by simp only [cost, mul_one]; omega
      simp [odd, this]
  intro z hz hz1
  have hz0 := (mem_erase.mp hz).1
  have hgt := hmin.trans_lt (unit_lt hy0 ((Nat.le_of_dvd hu hy.2.1).trans hP)
    (show 1 < z by omega))
  rw [no_cost hu hP hl]
  · simp [odd, hgt]
  intro s d _
  have : P / x < d + cost P y z := by omega
  simp [odd, this]

theorem append_small (hu : 0 < Q) (hP : Q ≤ P) (hx : eligible Q P x)
    (hl : ∀ q ∈ l, eligible Q P q) (hm : ∀ q ∈ m, eligible Q P q)
    (hs : ∀ q ∈ l, q ≤ x) :
    reading P (l ++ m) x = reading P m x + l.count x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hh : ∀ q ∈ l, eligible Q P q := fun q h => hl q (by simp [h])
    have hle : ∀ q ∈ l, q ≤ x := fun q h => hs q (by simp [h])
    have hrest : ∀ q ∈ l ++ m, eligible Q P q := by
      intro q h
      rcases List.mem_append.mp h with h | h
      · exact hh q h
      · exact hm q h
    rw [List.cons_append, cons_small hu hP hx (hl y (by simp)) hrest (hs y (by simp)),
      ih hh hle, List.count_cons]
    simp [add_assoc]

def upper (l : List ℕ) (x : ℕ) : List ℕ := l.filter fun q => decide (x < q)

theorem peel (hu : 0 < Q) (hP : Q ≤ P) (hx : eligible Q P x)
    (hl : ∀ q ∈ l, eligible Q P q) :
    reading P l x = reading P (upper l x) x + l.count x := by
  let lo := l.filter fun q => decide (q ≤ x)
  have hd : (lo ++ upper l x).Perm l := by
    have hv : (fun q => !decide (q ≤ x)) = (fun q => decide (x < q)) := by
      funext q
      by_cases h : q ≤ x
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    have hp := List.filter_append_perm (fun q => decide (q ≤ x)) l
    rw [hv] at hp
    exact hp
  have hlo : ∀ q ∈ lo, eligible Q P q := fun q h => hl q (List.mem_filter.mp h).1
  have hhi : ∀ q ∈ upper l x, eligible Q P q := fun q h => hl q (List.mem_filter.mp h).1
  have hs : ∀ q ∈ lo, q ≤ x := fun q h => of_decide_eq_true (List.mem_filter.mp h).2
  have hc : lo.count x = l.count x := List.count_filter (p := fun q => decide (q ≤ x))
    (by simp)
  have hr : reading P (lo ++ upper l x) x = reading P l x := perm hd _ _
  rw [← hr, append_small hu hP hx hlo hhi hs, hc]

theorem upper_perm (h : ∀ y, x < y → l.count y = m.count y) :
    (upper l x).Perm (upper m x) := by
  apply List.perm_iff_count.mpr
  intro y
  by_cases hy : x < y
  · have hf : (fun q => decide (x < q)) y = true := by simp [hy]
    unfold upper
    have hf' (r : List ℕ) := List.count_filter (p := fun q => decide (x < q))
      (l := r) (a := y) hf
    rw [hf', hf', h y hy]
  · have hz (r : List ℕ) : (upper r x).count y = 0 := by
      apply List.count_eq_zero.mpr
      simp [upper, hy]
    rw [hz, hz]

/-- Equal power-image lengths in degrees 2(P/q)+1 suffice for all
the truncation factors which are not p-powers. -/
theorem recover (hu : 0 < Q) (hP : Q ≤ P)
    (hl : ∀ q ∈ l, eligible Q P q) (hm : ∀ q ∈ m, eligible Q P q)
    (h : ∀ q, eligible Q P q → reading P l q = reading P m q) :
    l.Perm m := by
  have outside (r : List ℕ) (hr : ∀ q ∈ r, eligible Q P q)
      (q : ℕ) (hq : ¬eligible Q P q) : r.count q = 0 :=
    List.count_eq_zero.mpr fun hq' => hq (hr q hq')
  have high (q : ℕ) (hq : Q < q) : l.count q = m.count q := by
    have hn : ¬eligible Q P q := fun he => hq.not_ge (Nat.le_of_dvd hu he.2.1)
    rw [outside l hl q hn, outside m hm q hn]
  suffices all : ∀ y, 0 ≤ y → l.count y = m.count y from
    List.perm_iff_count.mpr fun y => all y (Nat.zero_le y)
  let A := fun a : ℕ => ∀ y, a ≤ y → l.count y = m.count y
  change A 0
  refine Nat.decreasingInduction' (motive := A) ?_ (Nat.zero_le (Q + 1)) high
  intro a _ _ ih y hy
  rcases hy.eq_or_lt with e | hlt
  · subst y
    by_cases he : eligible Q P a
    · have heq := h a he
      have hupper := upper_perm (l := l) (m := m) (x := a) ih
      have hs : reading P (upper l a) a = reading P (upper m a) a := perm hupper _ _
      rw [peel hu hP he hl, peel hu hP he hm, hs] at heq
      exact Nat.add_left_cancel heq
    · rw [outside l hl a he, outside m hm a he]
  exact ih y hlt

end Sample

end WittLayers

end
end CommutingLifts
