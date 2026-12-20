import DeathKernels.Transition

/-! Integrating factors make every downward entry strictly positive
at every positive time, for all increasing rate grids. -/

noncomputable section
namespace DeathKernels.Rates

open Set

variable (R : Rates)

theorem transition_pos (n i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : 0 < t) :
    0 < R.transition t n i := by
  induction n generalizing t with
  | zero =>
    rw [show i = 0 by omega, transition_diag]
    exact Real.exp_pos _
  | succ n ih =>
    rcases eq_or_lt_of_le hi with he | he
    · rw [he, transition_diag]
      exact Real.exp_pos _
    let f := fun s => Real.exp (R.x (n+1) * s) * R.transition s (n+1) i
    let g := fun s => Real.exp (R.x (n+1) * s) * R.x (n+1) * R.transition s n i
    have hd (s : ℝ) : HasDerivAt f (g s) s := by
      have h := (((hasDerivAt_id' s).const_mul (R.x (n+1))).exp).mul
        (R.transition_deriv s (n+1) i)
      convert h using 1
      simp only [g, Nat.add_sub_cancel]
      ring
    have hm : StrictMonoOn f (Ici 0) := by
      apply strictMonoOn_of_hasDerivWithinAt_pos (f' := g) (convex_Ici _)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt)
      intro s hs
      rw [interior_Ici, mem_Ioi] at hs
      exact mul_pos (mul_pos (Real.exp_pos _) (R.pos (Nat.succ_pos n))) (ih (by omega) s hs)
    have hf := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from mem_Ici.mpr ht.le) ht
    dsimp only [f] at hf
    rw [initial, if_neg he.ne', mul_zero] at hf
    exact pos_of_mul_pos_right hf (Real.exp_pos _).le

theorem transition_stochastic {t : ℝ} (ht : 0 ≤ t) : Stochastic (R.transition t) := by
  apply (stochastic_iff (R.transition_lower _)).mpr
  refine ⟨?_, R.transition_mass t⟩
  intro n i
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [initial]
    split
    · exact zero_le_one
    · exact le_rfl
  · rcases le_or_gt i n with hi | hi
    · exact (R.transition_pos _ _ hi _ h).le
    · rw [R.transition_lower t hi]

theorem transition_simple {t : ℝ} (ht : 0 < t) :
    Function.Injective (diag (R.transition t)) := by
  intro i j h
  unfold diag at h
  rw [transition_diag, transition_diag, Real.exp_eq_exp] at h
  exact R.strict.injective (neg_injective (mul_right_cancel₀ ht.ne' h))

end DeathKernels.Rates
