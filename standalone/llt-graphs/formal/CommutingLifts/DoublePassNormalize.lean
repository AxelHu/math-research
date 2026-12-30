module
public import CommutingLifts.DoublePassPreserve

/-!
# Normalizing one witness and removing the endpoint ambiguity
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

theorem adjust {b : ℕ} {v : ℕ → A.Next} (hv : A.step.Chain (b+1) v) :
    ∃ w : ℕ → A.Next, A.step.Chain (b+1) w ∧ v 0 - w 0 ∈ A.step.box (b+1) (b+1) ∧
      ∃ u c d, ∀ j, A.step.x (w j) - w (j+1) =
        (A.step.y^(b+1+j)) (A.p u 0 c d) := by
  obtain ⟨u, hu⟩ := hv.witness
  obtain ⟨a,t,c,d,rfl⟩ := A.p_surj u
  let k := A.p (A.s t) 0 0 0
  let g := fun j => A.step.gauge k (b+1+j)
  have hg : A.step.Chain (b+1) g := A.step.from_gauge _ _
  refine ⟨v+g, (A.step.chains _).add_mem hv hg, ?_, a + (A.y t - A.x t), c+t, d, ?_⟩
  · rw [Pi.add_apply, sub_add_cancel_left]
    apply (A.step.box _ _).neg_mem
    exact (A.step.box _ _).sub_mem (Submodule.mem_sup_left ⟨k,rfl⟩)
      (Submodule.mem_sup_right ⟨A.step.s k,rfl⟩)
  · intro j
    have he : A.p a t c d + (A.step.y (A.step.s k) - A.step.x (A.step.s k)) =
        A.p (a + (A.y t - A.x t)) 0 (c+t) d := by
      dsimp only [k]
      simp [A.step_s, A.ss, A.step_y, A.step_x, A.p_sub, A.p_add]
    rw [Pi.add_apply, Pi.add_apply, map_add, add_sub_add_comm, hu, ← he, map_add]
    exact congrArg _ (A.step.gauge_witness (b+1) k j)


theorem diff_from_y {i : ℕ} {z : A.Next} (hz : z ∈ range (A.step.y^i)) :
    z - A.step.s z ∈ A.step.box i i :=
  (A.step.box _ _).sub_mem (Submodule.mem_sup_right hz)
    (Submodule.mem_sup_left (A.step.flipped hz))

theorem pureEnds {i : ℕ} (hi : i ≤ R) {m : V} (hm : m ∈ A.box R R) :
    A.p 0 m (-A.s m) 0 ∈ A.step.box i i := by
  obtain ⟨u,w,rfl⟩ := A.box_iff.mp hm
  apply A.step.box_le hi hi
  cases R with
  | zero =>
    generalize A.p _ _ _ _ = z
    exact A.step.box_iff.mpr ⟨z, 0, by simp⟩
  | succ R =>
    have he := A.diff_from_y (i := R+1) (z := (A.step.y^(R+1)) (A.p 0 w 0 0))
      ⟨_,rfl⟩
    rw [A.step_ypow, A.step_s, A.p_sub] at he
    simp only [map_zero, sub_zero, zero_sub, sub_self] at he
    have hh : A.p 0 ((A.y^(R+1)) w) (-A.s ((A.y^(R+1)) w)) 0 =
        A.p 0 ((A.x^(R+1)) u + (A.y^(R+1)) w) (-A.s ((A.x^(R+1)) u + (A.y^(R+1)) w)) 0 := by
      rw [A.p_eq, map_add]
      refine ⟨rfl, ?_, ?_, by simp⟩
      · rw [sub_add_cancel_right]
        exact (range _).neg_mem ⟨_,rfl⟩
      · rw [neg_sub_neg, add_sub_cancel_right]
        exact A.flipped' ⟨_,rfl⟩
    rwa [← hh]

theorem replace_middle {b : ℕ} (hb : b < R) (n t m : V) (hm : m ∈ A.neg)
    (h : t-m ∈ A.box R R) :
    A.p n t (-A.s t) 0 - A.p n m m 0 ∈ A.step.box (b+1) (b+1) := by
  have hp := A.pureEnds hb h
  rw [map_sub, A.mem_neg.mp hm, sub_neg_eq_add, neg_add, ← sub_eq_add_neg] at hp
  rw [A.p_sub, sub_self, sub_self]
  exact hp

end Board

end DoublePass

end
end CommutingLifts
