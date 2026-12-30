module
public import CommutingLifts.DoublePassNormalize

/-!
# Reversing the chain transport up to an alternating joint endpoint
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

theorem fix_u {b : ℕ} (hb : b ≤ R) {m u : V} (h : m - (A.y^b) u ∈ range (A.y^R)) :
    ∃ u', (A.y^b) u' = m ∧ ∀ j, (A.y^(b+1+j)) u' = (A.y^(b+1+j)) u := by
  obtain ⟨v,hv⟩ := imLower hb h
  have hw : A.y ((A.y^b) v) = 0 := A.y_kill (by rwa [hv])
  refine ⟨u+v, ?_, ?_⟩
  · rw [map_add, hv, add_sub_cancel]
  · intro j
    rw [show b+1+j=j+(b+1) by omega, pow_add, pow_succ' A.y b]
    simp only [mul_apply_eq_comp, map_add, hw, map_zero, add_zero]

theorem reverse_lift [CharZero K] {b : ℕ} (hb : b < R) (w : ℕ → A.Next)
    (hw : A.step.Chain (b+1) w) (u c d : V)
    (he : ∀ j, A.step.x (w j) - w (j+1) =
        (A.step.y^(b+1+j)) (A.p u 0 c d)) :
    ∃ m ∈ A.chains b, m (R-b) ∈ range (A.x^R) ∧
      w 0 - A.firstMap m ∈ A.step.box (b+1) (b+1) := by
  choose n hn t ht using fun j => A.alt_rep (hw.alt j)
  have first : ∀ j, A.x (n j) - n (j+1) = (A.y^(b+1+j)) u ∧
      n j - t (j+1) ∈ range (A.x^R) ∧
      A.x (-A.s (t j)) - (-A.s (t (j+1))) - (A.y^(b+j)) u ∈ range (A.y^R) ∧
      -A.s (t j) ∈ A.lose := by
    intro j
    have e := he j
    rw [ht j, ht (j+1), A.step_x, A.p_sub, show b+1+j=b+j+1 by omega, A.step_ypow,
      A.p_eq, map_zero, map_zero, sub_zero, sub_zero, sub_zero] at e
    rw [show b+1+j=b+j+1 by omega]
    exact e
  have hv : ∀ j, R < b+1+j → n j = 0 ∧ t j ∈ range (A.x^R) := by
    intro j hj
    have e := hw.vanish j hj
    rw [ht j, A.p_zero] at e
    exact ⟨e.1, e.2.1⟩
  obtain ⟨a,ha,k,hk,he'⟩ := Submodule.mem_sup.mp (first 0).2.2.2
  have hk' : -A.s (t 0) - a ∈ A.box R R := by rw [← he',add_sub_cancel_left]; exact hk
  have ht0 : t 0 - a ∈ A.box R R := by
    have e := A.box_flip hk'
    rw [map_sub, map_neg, A.ss, A.mem_neg.mp ha, neg_sub_neg, ← neg_sub,
      Submodule.neg_mem_iff] at e
    exact e
  have hz : n 0 - t 1 ∈ range (A.x^R) := (first 0).2.1
  have h0 := (first 0).2.2.1
  have hs := A.flipped' hz
  rw [map_sub, A.mem_neg.mp (hn 0)] at hs
  have h0' : A.x a - n 0 - (A.y^b) u ∈ range (A.y^R) := by
    have heq := (range _).sub_mem ((range _).add_mem h0 hs) (A.x_box hk')
    rw [map_sub, add_zero] at heq
    convert heq using 1
    abel
  obtain ⟨v,hv',hv''⟩ := A.fix_u hb.le h0'
  refine ⟨insert a n, A.in_chains.mpr ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, v, ?_⟩
    · rintro (_ | j)
      · exact ha
      · exact hn j
    · rintro (_ | j) hj
      · omega
      · exact (hv j (by omega)).1
    · rintro (_ | j)
      · exact hv'.symm
      · change A.x (n j) - n (j+1) = (A.y^(b+j.succ)) v
        rw [show b+j.succ=b+1+j by omega, hv'', (first j).1]
  · let i := R-b-1
    rw [show R-b=i+1 by unfold i; omega, insert]
    have hi := (hv (i+1) (by unfold i; omega)).2
    simpa using (range _).add_mem (first i).2.1 hi
  · rw [ht 0]
    exact A.replace_middle hb _ _ _ ha ht0

end Board

end DoublePass

end
end CommutingLifts
