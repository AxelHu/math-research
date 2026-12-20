import FiniteHeightGrids.Fill

/-!
Any nonempty finite model can be improved while increasing just one
specified budget by one. Equality of costs means equality of all
upper cuts on the complete finite assignment problem. No optimizer,
contact or mixed-row hypothesis is needed.
-/

noncomputable section
namespace FiniteHeightGrids

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]
variable {μ : R → ℝ} {h : R → I → ℝ} {A : I → Finset ℝ}
variable {p q : ℝ} {w : I → ℝ} {m : I → ℕ}

theorem strict_column [Nonempty R] [Nontrivial I]
    (hp : 1 < p) (hq : 1 < q) (hw : ∀ i, 0 < w i)
    (ha : Valid μ h A) (hm : ∀ i, 0 < m i) (hA : ∀ i, (A i).card ≤ m i) (j : I) :
    advance p q w μ h m j := by
  by_cases hz : ∃ r, h r j = 0
  · obtain ⟨t,_,hh⟩ := fill_improves hp hq hw ha hz
    refine ⟨enlarged A j t,?_,hh⟩
    intro i
    by_cases hi : i = j
    · subst i
      simpa only [enlarged,if_true] using
        (Finset.card_insert_le t (A j)).trans (Nat.add_le_add_right (hA j) 1)
    · simpa [enlarged,hi] using hA i
  by_cases hmix : ∃ r i, 0 < h r j ∧ 0 < h r i ∧ i ≠ j
  · exact column_split hp hq hw ha hA hmix
  obtain ⟨i,hi⟩ := exists_ne j
  have hz' (r : R) : h r i = 0 := by
    by_contra he
    exact hmix ⟨r,i,lt_of_le_of_ne (ha.nonneg r j) (fun e => hz ⟨r,e.symm⟩),
      lt_of_le_of_ne (ha.nonneg r i) (Ne.symm he),hi⟩
  let A' (k : I) := if k = i then (∅ : Finset ℝ) else A k
  have ha' : Valid μ h A' := by
    refine ⟨ha.mass,ha.nonneg,ha.live,?_⟩
    intro r k
    by_cases hk : k = i
    · subst k
      exact Or.inl (hz' r)
    · simpa [A',hk] using ha.fits r k
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨t,_,hh⟩ := fill_improves hp hq hw ha' ⟨r,hz' r⟩
  refine ⟨enlarged A' i t,?_,hh⟩
  intro k
  by_cases hk : k = i
  · subst k
    simpa [A',enlarged,hi] using (show 1 ≤ m i from hm i)
  · simpa [A',enlarged,hk] using (hA k).trans
      (Nat.le_add_right (m k) (if k = j then 1 else 0))

end FiniteHeightGrids
