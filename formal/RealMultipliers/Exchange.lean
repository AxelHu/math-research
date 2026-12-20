import RealMultipliers.Swaps

/-! Moving an arbitrary block one period, or exchanging two blocks with
matching neighborhoods, preserves all short counts including cyclic ones. -/
namespace RealMultipliers.Blocks
variable {α : Type*} {k : ℕ}

theorem permute_three (A B C D : List α) :
    List.Perm (A ++ (B ++ (C ++ D))) (C ++ (B ++ (A ++ D))) := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_append]
  omega

theorem prefix_under {u v : List α} (h : u.take k = v.take k)
    (a : List α) : (a ++ u).take k = (a ++ v).take k :=
  prefix_append rfl rfl h

theorem common_after {u v : List α} (h : u.take k = v.take k)
    (hu : k ≤ u.length) (hv : k ≤ v.length) (a b : List α) :
    (u ++ a).take k = (v ++ b).take k := by
  rw [List.take_append_of_le_length hu, List.take_append_of_le_length hv, h]

theorem commute_with_tail (A B C : List α) (hc : k ≤ C.length)
    (ha : (A ++ C).take k = C.take k) (hb : (B ++ C).take k = C.take k) :
    Matched k (A ++ B ++ C) (B ++ A ++ C) := by
  refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, prefix_under hb A, prefix_under ha B, ha, hb]
  · intro j hj z
    have hc' := Nat.le_trans hj hc
    have ha' : (A ++ (C ++ z)).take j = (C ++ z).take j := by
      rw [← List.append_assoc, List.take_append_of_le_length (show j ≤ (A ++ C).length by
        rw [List.length_append]; omega), List.take_append_of_le_length hc']
      exact shorter ha hj
    have hb' : (B ++ (C ++ z)).take j = (C ++ z).take j := by
      rw [← List.append_assoc, List.take_append_of_le_length (show j ≤ (B ++ C).length by
        rw [List.length_append]; omega), List.take_append_of_le_length hc']
      exact shorter hb hj
    simp only [starts_append, List.append_assoc]
    rw [starts_congr hb' A, starts_congr ha' B, ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- The two exchanged subwords need not have equal length. -/
theorem exchange_contexts (X C A D Y B Z : List α) (hc : k ≤ C.length)
    (hd : k ≤ D.length) :
    Matched k (X ++ C ++ A ++ D ++ Y ++ C ++ B ++ D ++ Z)
      (X ++ C ++ B ++ D ++ Y ++ C ++ A ++ D ++ Z) := by
  let U := C ++ A
  let V := C ++ B
  let R := D ++ Y
  have hu : k ≤ U.length := by unfold U; rw [List.length_append]; omega
  have hv : k ≤ V.length := by unfold V; rw [List.length_append]; omega
  have hr : k ≤ R.length := by unfold R; rw [List.length_append]; omega
  have hpre : U.take k = V.take k := common_after rfl hc hc A B
  have hsuf : R.take k = D.take k := List.take_append_of_le_length hd
  have h : Matched k (U ++ (R ++ (V ++ D))) (V ++ (R ++ (U ++ D))) := by
    refine ⟨by simp only [List.length_append]; omega, common_after hpre hu hv _ _, ?_⟩
    intro j hj z
    have hU := Nat.le_trans hj hu
    have hV := Nat.le_trans hj hv
    have hD := Nat.le_trans hj hd
    have hR := Nat.le_trans hj hr
    have e₁ := common_after (shorter hsuf hj) hR hD (V ++ (D ++ z)) z
    have e₂ := common_after (shorter hsuf hj) hR hD (U ++ (D ++ z)) z
    have e₃ := common_after (shorter hpre hj) hU hV (D ++ z) (D ++ z)
    rw [starts_append j U, starts_append j R, starts_append j V D,
      starts_append j V, starts_append j R, starts_append j U D]
    simp only [List.append_assoc]
    rw [starts_congr e₁ U, starts_congr e₂ V, starts_congr e₃ R]
    exact permute_three _ _ _ _
  simpa only [U, V, R, List.append_assoc] using h.context X Z

theorem costed_exchange (X C A D Y B Z : List α) (hc : k ≤ C.length)
    (hd : k ≤ D.length) {m : ℕ} (h : Swaps m A B) :
    Matched k (X ++ C ++ A ++ D ++ Y ++ C ++ B ++ D ++ Z)
      (X ++ C ++ B ++ D ++ Y ++ C ++ A ++ D ++ Z) ∧
    Swaps (m+m) (X ++ C ++ A ++ D ++ Y ++ C ++ B ++ D ++ Z)
      (X ++ C ++ B ++ D ++ Y ++ C ++ A ++ D ++ Z) := by
  refine ⟨exchange_contexts _ _ _ _ _ _ _ hc hd, ?_⟩
  simpa only [List.append_assoc] using h.exchange (X ++ C) (D ++ Y ++ C) (D ++ Z)

end RealMultipliers.Blocks
