import IrregularPins.RankPersist

/-! The reverse order on each residue class does not duplicate any raw time. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {w J : ℕ}

/-- A residue row lists spatial times in decreasing order. -/
def slot (r : Fin (w+1)) (m i : ℕ) := r.val+(w+1)*(m-1-i)

theorem slot_inj {m : Fin (w+1) → ℕ} {r s : Fin (w+1)} {i j : ℕ}
    (hi : i < m r) (hj : j < m s) (h : slot r (m r) i = slot s (m s) j) :
    r = s ∧ i = j := by
  have he := congrArg (· % (w+1)) h
  simp only [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt,
    Nat.mod_eq_of_lt s.isLt] at he
  have hr : r = s := Fin.ext he
  subst s
  have hk := Nat.mul_left_cancel (Nat.succ_pos w) (Nat.add_left_cancel h)
  exact ⟨rfl,by omega⟩

theorem slot_sum (m : Fin (w+1) → ℕ)
    (fit : ∀ r, ∀ i < m r, slot r (m r) i < J)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    (∑ r, ∑ i ∈ range (m r), g (slot r (m r) i)) ≤ ∑ j ∈ range J, g j := by
  let s : Finset (Σ _ : Fin (w+1), ℕ) := univ.sigma (fun r => range (m r))
  let h (x : Σ _ : Fin (w+1), ℕ) := slot x.1 (m x.1) x.2
  have hi : Set.InjOn h (s : Set (Σ _ : Fin (w+1), ℕ)) := by
    rintro ⟨r,i⟩ hx ⟨t,k⟩ hy he
    obtain ⟨hs,hk⟩ := slot_inj (m:=m) (r:=r) (s:=t) (i:=i) (j:=k)
      (mem_range.mp (mem_sigma.mp hx).2) (mem_range.mp (mem_sigma.mp hy).2) he
    subst k
    subst t
    rfl
  have hf : s.image h ⊆ range J := by
    intro j hj
    obtain ⟨⟨r,k⟩,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (fit r k (mem_range.mp (mem_sigma.mp hx).2))
  have hh := sum_le_sum_of_subset_of_nonneg (f:=g) hf (fun j _ _ => hg j)
  rw [sum_image hi] at hh
  unfold s at hh
  rw [sum_sigma] at hh
  exact hh

theorem slot_length (m : Fin (w+1) → ℕ)
    (fit : ∀ r, ∀ i < m r, slot r (m r) i < J) :
    (∑ r, (m r : ℝ)) ≤ J := by
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
    slot_sum m fit (fun _ => 1) (fun _ => zero_le_one)

end IrregularPins.Persist
