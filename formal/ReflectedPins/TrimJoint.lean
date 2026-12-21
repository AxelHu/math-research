import ReflectedPins.TrimRows

/-! Deriving the terminal joint budget from the untrimmed path, including both endpoint shifts. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


theorem shift_sum (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, x (i+1)) = (∑ i ∈ range n, x i)+x n-x 0 :=
  eq_sub_of_add_eq ((sum_range_succ' x n).symm.trans (sum_range_succ x n))

theorem shift_interval (x : ℕ → ℝ) {a n : ℕ} (hn : a ≤ n) :
    (∑ i ∈ Ico a n, x (i+1)) = (∑ i ∈ Ico a n, x i)+x n-x a := by
  rw [sum_Ico_eq_sub _ hn,sum_Ico_eq_sub _ hn,shift_sum,shift_sum]
  ring

namespace Sample

variable {n p : ℕ} {q s t E : ℝ} (P : Sample n p q s t E)

def cut (i : ℕ) := min (P.x i) (min (P.α i) (P.rank i))
def fee (i : ℕ) := max (P.used i + P.joint i - p - 2*flag P.live i) 0

def marks (j : ℕ) : ℝ := (P.active.filter fun i => i < j).card
def space (j : ℕ) : ℝ := ∑ i ∈ range j, P.x i

theorem space_bound {j : ℕ} (hj : j ≤ n) : P.space j ≤ P.rows.X j+2*E := by
  have hs : P.space j ≤
      (∑ i ∈ range j, (P.cut i + (max (P.x i-P.α i) 0 + max (P.x i-P.rank i) 0))) := by
    apply sum_le_sum
    intro i _
    have ha := le_max_left (P.x i-P.α i) 0
    have hb := le_max_left (P.x i-P.rank i) 0
    have hc := le_max_right (P.x i-P.α i) 0
    have hd := le_max_right (P.x i-P.rank i) 0
    rw [←sub_le_iff_le_add]
    exact le_min (by linarith only [hc,hd])
      (le_min (by linarith only [ha,hd]) (by linarith only [hb,hc]))
  rw [sum_add_distrib] at hs
  have he : (∑ i ∈ range j, (max (P.x i-P.α i) 0 + max (P.x i-P.rank i) 0)) ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hj)
      (fun _ _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _))).trans P.excess
  have hh : P.rows.X j = (∑ i ∈ range j, P.cut (i+1)) := by
    apply sum_congr rfl
    intro i _
    simp [rows,used,cut]
  rw [hh,shift_sum]
  have hv : 0 ≤ P.cut j := le_min (P.spatial_nn j)
    (le_min (P.incoming_nn j) (Nat.cast_nonneg _))
  have hw : P.cut 0 ≤ p := (min_le_right _ _).trans
    ((min_le_right _ _).trans (Nat.cast_le.mpr (P.affine 0)))
  linarith only [P.size,he,hs,hv,hw]

theorem source_used : (s-1)*n ≤ P.rows.X n + 5*E := by
  have hs : (s-1)*n ≤ P.space n+E := P.source
  linarith only [P.space_bound (le_refl n),hs,P.pos]

theorem flags : (∑ i ∈ range n, flag P.rejected i) ≤ E := by
  unfold flag
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply le_trans _ P.reject_count
  apply Nat.cast_le.mpr
  exact card_le_card fun i hi => (mem_filter.mp hi).2

theorem cost : (∑ i ∈ range n, P.fee (i+1)) ≤ 5*E := by
  have hs : (∑ i ∈ range n, P.fee i) ≤
      ∑ i ∈ range n, (max (P.x i+P.joint i-p-2*flag P.active i) 0 +
        2*flag P.rejected i) := by
    apply sum_le_sum
    intro i _
    have hn : 0 ≤ flag P.rejected i := by unfold flag;split <;> norm_num
    apply max_le
    · linarith only [P.retain i,(P.trim_bounds i).1,
        le_max_left (P.x i+P.joint i-p-2*flag P.active i) 0]
    · exact add_nonneg (le_max_right _ _) (by linarith only [hn])
  rw [sum_add_distrib,←mul_sum] at hs
  have hn : 0 ≤ flag P.live n := by unfold flag;split <;> norm_num
  have he : P.fee n ≤ E := max_le (by
    linarith only [(P.trim_bounds n).2.1,min_le_right (P.α n) (p:ℝ),
      P.joint_upper n,P.size,hn,show P.capped n = min (P.α n) (p:ℝ) from rfl]) P.pos.le
  have hf : 0 ≤ P.fee 0 := le_max_right _ _
  rw [shift_sum]
  linarith only [he,hf,hs,P.budget,P.flags,P.pos]

def terminal : P.rows.Joint s t where
  value := P.joint
  source := P.source_used
  pins := by
    rw [shift_sum]
    linarith only [P.pins,P.joint_upper 0,P.joint_nn n,P.size,P.pos]
  budget := P.cost
  suffix := by
    intro a ha
    rw [shift_interval _ ha]
    linarith only [P.suffix_bound a ha,P.joint_upper a,P.joint_nn n,P.size,P.pos]

end Sample

def Raw (p : ℕ) (q s t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (E : ℝ), E ≤ ε*n ∧ Nonempty (Sample n p q s t E)

theorem Raw.ready {p : ℕ} {q s t : ℝ} (h : Raw p q s t) : Ready p q s t := by
  intro ε he
  obtain ⟨n,E,hE,⟨P⟩⟩ := h (ε/5) (by linarith)
  exact ⟨n,5*E,P.rows,by linarith only [hE],P.integral,⟨P.terminal⟩⟩

theorem raw_threshold {p : ℕ} {q s t : ℝ}
    (h : Raw p q s t) (ht : (p:ℝ)/2 ≤ t)
    (hq : q ≤ p) (hh : 0 < rate p q) :
    critical (p+1) s t (gamma p q) ≤ 0 :=
  integer_threshold h.ready ht hq hh

end ReflectedPins
