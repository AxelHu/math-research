import SharpChain.SharpAt

/-! A balanced allocation puts q+1 points on exactly t of its two-step
pieces and q on the others. -/

noncomputable section
namespace SharpChain.Profile

open SharpChain.Separation

variable {W : ℕ → ℕ} {d n q t : ℕ}

theorem balanced_allocation (hw : ∀ j, q+1 ≤ W j) (hd : 2 ≤ d) (ht : t ≤ singleCount d) :
    Allocation W q 0 d (baseCost q d + t)
      (Path.sharp d - ((↑(singleCount d-t):ℝ)/q + (t:ℝ)/((q:ℝ)+1))) := by
  induction d using Nat.strong_induction_on generalizing t with
  | h d ih =>
    rcases d with _|_|_|_|m
    · omega
    · omega
    · have hu := hw 1
      have h : Allocation W q 0 (0+2) (0+(q+t)) (0+unitValue (q+t)) :=
        Allocation.two Allocation.empty (by omega) (by change q+t ≤ W 1; norm_num [singleCount] at ht; omega)
      norm_num [singleCount] at ht
      rcases show t = 0 ∨ t = 1 by omega with he|he
      · subst t
        norm_num [baseCost,singleCount,Path.sharp,unitValue] at h ⊢
        exact h
      subst t
      norm_num [baseCost,singleCount,Path.sharp,unitValue] at h ⊢
      exact h
    · have h := Allocation.three (Allocation.empty (W := W) (k := q) (i := 0))
      norm_num [singleCount] at ht
      subst t
      norm_num [baseCost,singleCount,Path.sharp] at h ⊢
      exact h
    change t ≤ singleCount (m+2+2) at ht
    rw [count_add_two (m+2) (by omega)] at ht
    change Allocation W q 0 (m+2+2) (baseCost q (m+2+2) + t)
      (Path.sharp (m+2+2) - ((↑(singleCount (m+2+2)-t):ℝ)/q + (t:ℝ)/((q:ℝ)+1)))
    rw [base_two q (m+2) (by omega), sharp_add_two (m+2), count_add_two (m+2) (by omega)]
    cases t with
    | zero =>
      have h := Allocation.two (ih (m+2) (by omega) (by omega) (Nat.zero_le _))
        le_rfl ((Nat.le_succ q).trans (hw (m+2+1)))
      convert h using 1
      simp only [Nat.sub_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero,unitValue]
      ring
    | succ t =>
      have h := Allocation.two (ih (m+2) (by omega) (by omega) (show t ≤ singleCount (m+2) by omega))
        (Nat.le_succ q) (hw (m+2+1))
      convert h using 1
      · omega
      rw [show singleCount (m+2)+1-(t+1) = singleCount (m+2)-t by omega]
      simp only [Nat.cast_succ,unitValue]
      ring

theorem budget_parameters (hq : 19221 ≤ average d n) :
    0 < singleCount d ∧ extra d n < singleCount d ∧
      baseCost (average d n) d + extra d n = n := by
  have ha : 0 < singleCount d := by
    by_contra! h
    simp [average,Nat.eq_zero_of_le_zero h] at hq
  have hb : 42*(d%2) ≤ n := by
    by_contra! h
    simp [average,Nat.sub_eq_zero_of_le h.le] at hq
  refine ⟨ha,Nat.mod_lt _ ha,?_⟩
  rw [baseCost,average,extra,Nat.add_right_comm,Nat.div_add_mod,Nat.sub_add_cancel hb]

theorem balanced_witness (hd : 2 ≤ d) (hq : 19221 ≤ average d n)
    (hw : ∀ j, average d n + 1 ≤ W j) :
    Nonempty (Witness W d n (Path.sharp d - budgetLoss d n)) := by
  obtain ⟨_,ht,he⟩ := budget_parameters hq
  have hu := balanced_allocation hw hd ht.le
  rw [he] at hu
  exact hu.realize (by omega) (fun j _ _ => (by omega : 21 ≤ average d n + 1).trans (hw j))

end SharpChain.Profile
