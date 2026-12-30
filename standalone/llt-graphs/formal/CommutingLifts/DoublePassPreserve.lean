module
public import CommutingLifts.DoublePassPreimage

/-!
# Propagation of the divided-difference property and simultaneous preservation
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

theorem step_h (i : ℕ) (a b c d : V) :
    ∃ e, A.step.h (i+1) (A.p a b c d) = A.p (A.h (i+1) a)
      (A.h i a + (A.y^i) b) (A.h i a + (A.x^i) c) e := by
  induction i with
  | zero =>
    refine ⟨d, ?_⟩
    simp [hx,h_zero]
  | succ i ih =>
    obtain ⟨e,he⟩ := ih
    rw [A.step.hx, he, A.step_x, A.step_ypow, A.p_add]
    refine ⟨A.h i a + (A.x^i) c + (A.y^i) b, ?_⟩
    rw [← A.hx (i+1), map_add, pow_succ' A.x i, mul_apply_eq_comp]
    rw [add_right_comm (A.x (A.h i a)) _ ((A.y^i) a), ← A.hx]

variable [CharZero K]

theorem canonical {a b c d : V} (h : A.p a b c d ∈ A.step.neg) :
    A.p a b c d = A.p a b (-A.s b) 0 := by
  rw [A.step.mem_neg, A.step_s, A.p_neg, A.p_eq] at h
  have hd : d ∈ A.lose := by
    have he := h.2.2.2
    rw [sub_neg_eq_add] at he
    rw [← twice (K := K) d]
    exact A.lose.smul_mem _ he
  refine (A.p_eq ..).mpr ⟨rfl, by simp, ?_, by simpa using hd⟩
  simpa [add_comm] using h.2.2.1

omit [CharZero K] in
theorem neg_p {n : V} (hn : n ∈ A.neg) (m : V) : A.p n m (-A.s m) 0 ∈ A.step.neg := by
  rw [A.step.mem_neg, A.step_s, A.p_neg, A.mem_neg.mp hn, map_neg, A.ss, neg_zero, neg_neg]

theorem drop_part {m : V} (hm : -A.s m - m ∈ A.lose) : m ∈ A.lose := by
  have hz : m - A.s m ∈ A.neg := by rw [A.mem_neg, map_sub, A.ss, neg_sub]
  have he := A.lose.sub_mem (A.negLose hz) hm
  rw [show m - A.s m - (-A.s m - m) = m + m by abel] at he
  rw [← twice (K := K) m]
  exact A.lose.smul_mem _ he

theorem reset (hI : A.I) (hII : A.II) {m : V} (hm : m ∈ A.lose)
    (hy : A.y m ∈ range (A.x^R)) :
    ∃ t ∈ A.neg, A.h (R+1) t = 0 ∧
      ∃ c, A.h R t + (A.y^R) c - m ∈ range (A.x^R) := by
  obtain ⟨q,hq,k,hk,rfl⟩ := Submodule.mem_sup.mp hm
  rw [map_add] at hy
  have hy' : A.y q ∈ range (A.x^R) := by
    simpa using (range (A.x^R)).sub_mem hy (A.y_box hk)
  have hx := A.flipped' hy'
  rw [A.sy, A.mem_neg.mp hq, map_neg, Submodule.neg_mem_iff] at hx
  obtain ⟨t,ht,ht',v,hv⟩ := A.decomposition hI hII (m := q) ⟨hq,hx⟩
  obtain ⟨a,b,he⟩ := A.box_iff.mp hk
  refine ⟨t, ht, ht', b-A.s v, -(v+a), ?_⟩
  rw [← he, hv, gauge, map_neg, map_add, map_sub]
  abel

theorem stepI (hI : A.I) (hII : A.II) : A.step.I := by
  intro z hz he
  obtain ⟨n,hn,m,rfl⟩ := A.alt_rep hz
  rw [A.step_x, A.step_y, A.p_eq] at he
  obtain ⟨w,hw,rfl⟩ := hI _ hn he.1
  have h1 := he.2.1
  rw [A.hy] at h1
  have h2 : A.y (m - A.h R w) ∈ range (A.x^R) := by
    rw [map_sub, show A.y m - A.y (A.h R w) =
      (A.x^R) w - (A.y (A.h R w) + (A.x^R) w - A.y m) by abel]
    exact (range _).sub_mem ⟨w,rfl⟩ h1
  have h3 := A.lose.sub_mem (A.drop_part he.2.2.2) (A.negLose (A.hneg R hw))
  obtain ⟨t,ht,ht',c,hc⟩ := A.reset hI hII h3 h2
  have hwt := A.neg.add_mem hw ht
  have hn' := A.neg_p hwt c
  refine ⟨_, hn', ?_⟩
  obtain ⟨e,he⟩ := A.step_h R (w+t) c (-A.s c) 0
  have halt := A.step.hneg (R+1) hn'
  rw [he] at halt ⊢
  rw [A.canonical halt, A.p_eq, map_add, ht', add_zero]
  have h : A.h R (w+t) + (A.y^R) c - m ∈ range (A.x^R) := by
    rw [map_add, show A.h R w + A.h R t + (A.y^R) c - m =
        A.h R t + (A.y^R) c - (m - A.h R w) by abel]
    exact hc
  refine ⟨rfl, h, ?_, by simp⟩
  rw [neg_sub_neg, ← map_sub]
  exact A.flipped' (by rw [← neg_sub]; exact (range _).neg_mem h)

theorem preserve (hI : A.I) (hII : A.II) (hIII : A.III) :
    A.step.I ∧ A.step.II ∧ A.step.III :=
  ⟨A.stepI hI hII, A.stepII hII, A.stepIII hIII⟩

end Board

end DoublePass

end
end CommutingLifts
