import TangentChains.MarkedRigidity

/-! In every linear direction through the mark one can take a
nonzero step and its double. Only the ball indexed by the last
nonvanishing coordinate needs to move. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ}

theorem shift_sq (i : Fin n) (v : Vec n) (t : ℝ) :
    sq (row i + t • v) = 1 + 2 * t * (orientation i * v i) + t^2 * sq v := by
  rw [← row_sq i,← row_pair i v]
  simp only [sq,pairing,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem shift_mem {i : Fin n} {v : Vec n} (hz : ∀ j, i < j → v j = 0)
    {t : ℝ} (hs : sq (row i + t • v) ≤ 1) : mark + t • v ∈ body n := by
  let z (k j : Fin n) := row k j + if k = i then t * v j else 0
  refine ⟨z,?_,?_⟩
  · intro k
    by_cases hk : k = i
    · subst k
      have he : z i = row i + t • v := by ext j; simp [z]
      rw [he]
      exact ⟨hs,fun j hj => by simp [row,hj.ne',hz j hj]⟩
    have he : z k = row k := by ext j; simp [z,hk]
    rw [he]
    exact ⟨(row_sq k).le,fun j hj => if_neg hj.ne'⟩
  intro j
  simp [z,mark,row,Finset.sum_add_distrib,add_assoc]

theorem two_steps {v : Vec n} (hv : v ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ mark + t • v ∈ body n ∧ mark + (2*t) • v ∈ body n := by
  have hu : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi,hh⟩ := last_bad (fun i => v i ≠ 0) hu
  have hz (j) (hj : i < j) : v j = 0 := not_not.mp (hh j hj)
  have hp : 0 < sq v := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  have hn : orientation i ≠ 0 := by
    intro h
    have he := orientation_sq i
    rw [h] at he
    norm_num at he
  let t := -(orientation i * v i) / sq v
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hn hi)) hp.ne'
  have he : orientation i * v i = -(t * sq v) := by
    unfold t
    rw [div_mul_cancel₀ _ hp.ne',neg_neg]
  refine ⟨t,ht,shift_mem hz ?_,shift_mem hz ?_⟩
  · rw [shift_sq,he]
    linarith only [mul_nonneg (sq_nonneg t) hp.le]
  rw [shift_sq,he]
  exact le_of_eq (by ring)

end TangentChains.Marked
