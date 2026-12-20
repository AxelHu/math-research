import SharpChain.Allocation

/-! Removing one point from a long step costs at most 1/(q(q+1)).
Increasing a short step to the minimum width k saves at least that
much score for each newly assigned point. -/

noncomputable section
namespace SharpChain.Profile

variable {k q n i j c : ℕ} {W : ℕ → ℕ} {s : ℝ}

theorem unit_diff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    unitValue b - unitValue a = ((b:ℝ)-a)/((a:ℝ)*b) := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have h' : (0:ℝ) < b := by exact_mod_cast hb
  unfold unitValue
  field_simp
  ring

theorem remove_one (hq : 0 < q) (hn : q < n) :
    unitValue n ≤ unitValue (n-1) + pointCost q := by
  have ha : (q:ℝ) ≤ ↑(n-1) := by exact_mod_cast (show q ≤ n-1 by omega)
  have hb : (q:ℝ)+1 ≤ n := by exact_mod_cast hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [add_comm, ← sub_le_iff_le_add, unit_diff (by omega) (by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_sub_cancel]
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at ha
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (q:ℝ)*((q:ℝ)+1))
    (mul_le_mul ha hb (by positivity) (hq'.le.trans ha))

theorem raise_to_min (H : Settings k q) (hn : n ≤ k) :
    1-1/(↑(max 1 n):ℝ) ≤ unitValue k + pointCost q*((n:ℝ)-k) := by
  have hk := H.large
  have hk' : 0 < k := by omega
  by_cases hz : n = 0
  · subst n
    norm_num [unitValue]
    linarith only [H.bound,cost_nonneg q, one_div (k:ℝ)]
  have hn' : 0 < n := by omega
  rw [max_eq_right hn']
  have ha : (n:ℝ) ≤ k := by exact_mod_cast hn
  have hb : (k:ℝ) ≤ q := by exact_mod_cast H.order
  have h1 : pointCost q ≤ 1/((n:ℝ)*k) := by
    unfold pointCost
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (ha.trans hb) (by linarith) (by positivity) (by positivity))
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha)
  rw [mul_one_div, ← unit_diff hn' hk'] at h2
  change unitValue n ≤ _
  linarith only [h2]

/-- A high-cost allocation always has a reducible two-step piece.
This uses the parity budget, not any regularity of the capacity profile. -/
theorem Allocation.reduce_one (h : Allocation W k i j c s) (H : Settings k q)
    (hc : baseCost q (j-i) < c) :
    ∃ m t, Allocation W k i j m t ∧ m+1 = c ∧ s ≤ t + pointCost q := by
  have hk := H.large
  have hq := H.order
  induction h with
  | empty => omega
  | @two j c s n h hn hw ih =>
    by_cases hg : q < n
    · exact ⟨c+(n-1),s+unitValue (n-1),.two h (by omega) (by omega),by omega,
        by linarith only [remove_one (by omega : 0 < q) hg]⟩
    have hs := h.span
    rw [show j+2-i = (j-i)+2 by omega,base_two q (j-i) (by omega)] at hc
    obtain ⟨m,t,hm,he,ht⟩ := ih (by omega)
    exact ⟨m+n,t+unitValue n,.two hm hn hw,by omega,by linarith only [ht]⟩
  | @three j c s h ih =>
    have hs := h.span
    rw [show j+3-i = (j-i)+3 by omega] at hc
    have hb := base_three (by omega : 42 ≤ q) (j-i) (by omega)
    obtain ⟨m,t,hm,he,ht⟩ := ih (by omega)
    exact ⟨m+42,t+200/189,.three hm,by omega,by linarith only [ht]⟩

/-- The full excess can be removed while losing at most its linear cost. -/
theorem Allocation.trim (h : Allocation W k i j c s) (H : Settings k q)
    (hn : baseCost q (j-i) ≤ n) (hc : n ≤ c) :
    ∃ t, Allocation W k i j n t ∧ s + pointCost q*((n:ℝ)-c) ≤ t := by
  induction c using Nat.strong_induction_on generalizing s with
  | h c ih =>
    rcases hc.eq_or_lt with he|he
    · subst c
      exact ⟨s,h,by simp⟩
    obtain ⟨m,t,hm,he',ht⟩ := h.reduce_one H (hn.trans_lt he)
    obtain ⟨u,hu,hs⟩ := ih m (by omega) hm (by omega)
    refine ⟨u,hu,?_⟩
    rw [← he',Nat.cast_add,Nat.cast_one]
    linarith only [hs,ht]

end SharpChain.Profile
