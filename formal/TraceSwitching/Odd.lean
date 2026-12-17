import TraceSwitching.Carry

/-! The odd-base isolation test and the exceptional five-place carry. -/

namespace TraceSwitching
variable {I : Type*} [Fintype I]

theorem both_signs (c : I → ℤ) (sum : ∑ i, c i = 0)
    (nz : ∃ i, c i ≠ 0) : (∃ i, 0 < c i) ∧ (∃ j, c j < 0) := by
  obtain ⟨i, hi⟩ := nz
  constructor
  · by_contra! bad
    have z : ∑ j, -c j = 0 := by rw [Finset.sum_neg_distrib, sum, neg_zero]
    have H := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => neg_nonneg.mpr (bad j))).mp z i
      (Finset.mem_univ i)
    exact hi (neg_eq_zero.mp H)
  · by_contra! bad
    exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => bad j)).mp sum i
      (Finset.mem_univ i))

theorem run_end (s : Equiv.Perm I) (cycle : ∀ x y, ∃ n : ℕ, (s^[n]) x = y)
    (A : I → Prop) (x y : I) (h : A x) (g : ¬ A y) : ∃ i, A i ∧ ¬ A (s i) := by
  classical
  by_contra! he
  apply g
  obtain ⟨n, rfl⟩ := cycle x y
  clear g
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact he _ ih

/-- It suffices to rule out disjoint transitions of the two signs. -/
theorem isolated (s : Equiv.Perm I) (cycle : ∀ x y, ∃ n : ℕ, (s^[n]) x = y)
    {h : ℤ} (ht : 1 ≤ h) (v c : I → ℤ)
    (bound : ∀ i, -h ≤ v i ∧ v i ≤ h)
    (ends : ∀ i j, v i = -h → 0 < v (s i) → v j = h → v (s j) < 0 →
      s i = j ∨ s j = i)
    (sum : ∑ i, c i = 0)
    (budget : ∑ i, |v i + (2*h+1)*c i - c (s.symm i)| ≤ ∑ i, |v i|) :
    ∀ i, c i = 0 := by
  by_contra! nz
  have H := local_rule s.symm ht v c bound budget
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := both_signs c sum nz
  obtain ⟨i,hi,hsi⟩ := run_end s cycle (fun j => 0 < c j) x y hx (not_lt.mpr hy.le)
  obtain ⟨j,hj,hsj⟩ := run_end s cycle (fun j => c j < 0) y x hy (not_lt.mpr hx.le)
  have F := (H (s i)).2.1
  have G := (H (s j)).2.2
  rw [s.symm_apply_apply] at F G
  obtain ⟨zi,vi⟩ := (F hi).resolve_left hsi
  obtain ⟨zj,vj⟩ := (G hj).resolve_left hsj
  have A := (H i).1
  have B := (H j).1
  rcases ends i j (by omega) vi (by omega) vj with e|e
  · rw [e] at zi
    exact hj.ne zi
  · rw [e] at zj
    exact hi.ne' zj

theorem tie_five (h a b c d e : ℤ) (hp : 0 < h)
    (s : a+b+c+d+e = 0)
    (B : Rule h (-h) b a) (C : Rule h h c b)
    (D : Rule h 0 d c) (E : Rule h h e d) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = -1) := by
  unfold Rule at *
  omega

/-- At the alternative, the two absolute weights still add to 4h. -/
theorem alternative (h : ℤ) (hp : 0 < h) :
    |1-h| + |h+1| + |h-1| + |-1-h| = 4*h ∧
    (1-h)+(h+1)+(h-1)+(-1-h) = 0 := by
  simp only [absv]
  omega

end TraceSwitching
