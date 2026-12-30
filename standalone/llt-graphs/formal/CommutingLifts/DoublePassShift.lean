module
public import CommutingLifts.DoublePassChains

/-!
# The kernel of the transported initial class is the image of the shift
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

theorem same_middle {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R) (n m : V)
    (hm : m ∈ A.neg) :
    A.p n m m 0 ∈ A.step.box (a+1) (b+1) ↔
    ∃ z ∈ A.neg, z ∈ A.box a b ∧ A.x m - n = A.y (A.x z - m) ∧
      A.x z - m ∈ range (A.y^b) := by
  rw [A.membership (hab.trans hb) hb]
  constructor
  · rintro ⟨z,hz,hb',rfl,_,h⟩
    refine ⟨z,hz,hb',?_, (range _).neg_mem_iff.mp ?_⟩
    · rw [map_sub, commuteAt A.xy]
      abel
    · rwa [neg_sub]
  · rintro ⟨z,hz,he,hn,h⟩
    have hf := A.flipped h
    rw [map_sub, A.sx, A.mem_neg.mp hz, A.mem_neg.mp hm, map_neg, neg_sub_neg] at hf
    refine ⟨z,hz,he,?_,imLower hab hf,?_⟩
    · rw [map_sub, ← commuteAt A.xy] at hn
      rw [← sub_sub_cancel (A.x m) n, hn]
      abel
    · rw [← neg_sub]
      exact (range _).neg_mem h

def firstMap : (ℕ → V) →ₗ[K] A.Next where
  toFun m := A.p (m 1) (m 0) (m 0) 0
  map_add' _ _ := by simp [A.p_add]
  map_smul' _ _ := by simp [A.p_smul]

def insert (z : V) (m : ℕ → V) : ℕ → V
  | 0 => z
  | j+1 => m j

/-- The relation propagated by one common witness is essential in this step. -/
theorem prepend {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R) {m : ℕ → V}
    (hm : m ∈ A.stop b) (hp : A.firstMap m ∈ A.step.box (a+1) (b+1)) :
    ∃ z, insert z m ∈ A.start a b := by
  have h : A.Chain b m := hm.1
  obtain ⟨z,hz,he,hn,w,hw⟩ := (A.same_middle hab hb _ _ (h.alt 0)).mp hp
  obtain ⟨u,hu⟩ := h.witness
  have h0 := hu 0
  rw [add_zero, hn, ← hw] at h0
  refine ⟨z, ⟨A.in_chains.mpr ?_, he⟩⟩
  refine ⟨?_, ?_, w, ?_⟩
  · intro j
    cases j with
    | zero => exact hz
    | succ j => exact h.alt j
  · intro j hj
    cases j with
    | zero => omega
    | succ j =>
      by_cases ht : R < b+j
      · exact h.vanish j ht
      · rw [insert, show j = R-b by omega]
        exact hm.2
  · intro j
    cases j with
    | zero => exact hw.symm
    | succ j =>
      change A.x (m j) - m (j+1) = (A.y^(b+j.succ)) w
      rw [hu, add_comm b j, show b+j.succ = j+(b+1) by omega,
        pow_add, pow_add A.y j (b+1), pow_succ' A.y b]
      simp only [mul_apply_eq_comp, h0]

theorem tail_image {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R) :
    (A.start a b).map tailMap =
      A.stop b ⊓ (A.step.box (a+1) (b+1)).comap A.firstMap := by
  ext m
  rw [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have h : A.Chain b m := hm.1
    obtain ⟨w,hw⟩ := h.witness
    have h0 := hw 0
    rw [add_zero] at h0
    refine ⟨A.tail_stop hm, (A.same_middle hab hb (m 2) (m 1) (h.alt 1)).mpr ?_⟩
    exact ⟨m 0, h.alt 0, hm.2, by rw [hw 1, h0, pow_succ', mul_apply_eq_comp], w, h0.symm⟩
  · rintro ⟨h,hp⟩
    obtain ⟨z, hz⟩ := A.prepend hab hb h hp
    exact ⟨insert z m, hz, rfl⟩

/-- A chain with zero penultimate term defines a chain on the next board. -/
theorem transport {b : ℕ} {m : ℕ → V} (hm : m ∈ A.stop b) :
    A.step.Chain (b+1) (fun j => A.p (m (j+1)) (m j) (m j) 0) := by
  have h : A.Chain b m := hm.1
  obtain ⟨u,hu⟩ := h.witness
  refine ⟨?_, ?_, A.p u 0 0 0, ?_⟩
  · intro j
    rw [A.step.mem_neg, A.step_s, A.p_neg, A.mem_neg.mp (h.alt j),
      A.mem_neg.mp (h.alt _), neg_zero]
  · intro j hj
    rw [h.vanish _ (by omega)]
    by_cases ht : R < b+j
    · rw [h.vanish j ht, A.p0]
    · have hz : m (R-b) = 0 := hm.2
      rw [show j = R-b by omega, hz, A.p0]
  · intro j
    rw [A.step_x, A.p_sub, show b+1+j = b+j+1 by omega, A.step_ypow, add_assoc b j 1,
      hu (j+1), hu j, sub_self, map_zero, map_zero, sub_zero]
    exact (A.p_eq ..).mpr ⟨rfl, by simp, by simp, by rw [sub_zero]; exact A.negLose (h.alt _)⟩

end Board

end DoublePass

end
end CommutingLifts
