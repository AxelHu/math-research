import PeakCoeff.Link.NearPeak

/-! Strictness away from zero already follows from the abstract tail
gap. If the modulus equals one at x, all children agree exactly and
x is a period of the modulus. No positivity assumption beyond the
weighted similarity equation is needed. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology Set Metric

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : PeakSystem I V)

theorem exact_alignment {x : V} (hx : ‖T.F x‖=1) (i : I) :
    T.c i x * T.F (T.L i x)=T.F x ∧ ‖T.F (T.L i x)‖=1 := by
  let U : PeakSystem I V := {T with
    θ := 1
    θ_pos := one_pos
    tail := fun ε hε => ⟨0,fun y _ => (T.bounded y).trans (le_add_of_nonneg_right hε.le)⟩
  }
  have h := U.one_child_bound (x:=x) (δ:=0) (show (0:ℝ) ≤ 1 from zero_le_one)
    (by change 1-0 ≤ ‖T.F x‖; rw [hx,sub_zero])
    (fun j => by change ‖T.F (T.L j x)‖ ≤ 1+0; rw [add_zero]; exact T.bounded _) i
  change T.p i*‖T.c i x*T.F (T.L i x)-T.F x‖^2 ≤ 4*1*0 at h
  rw [mul_zero] at h
  have hq := nonpos_of_mul_nonpos_right h (T.p_pos i)
  have he : T.c i x * T.F (T.L i x)=T.F x :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by simpa using hq)
      le_rfl) (norm_nonneg _)))
  have hi := congrArg norm he
  rw [norm_mul,T.char_unit,one_mul,hx] at hi
  exact ⟨he,hi⟩

theorem exact_period {x : V} (hx : ‖T.F x‖=1) (z : V) : T.F (x+z) = T.F x*T.F z := by
  obtain ⟨C,hC,h⟩ := T.initial_correlation
  have hh (n : ℕ) (y w : V) (hy : ‖T.F y‖=1) :
      ‖T.correlation y w‖ ≤ C*T.β^n*‖w‖ := by
    induction n generalizing y w with
    | zero => rw [pow_zero,mul_one]; exact h y w
    | succ n ih =>
      refine (T.correlation_step y w (A:=C*T.β^(n+1)*‖w‖) (ε:=0) ?_ ?_).trans (by rw [add_zero])
      · intro i
        refine (ih _ _ (exact_alignment T hy i).2).trans ?_
        exact (mul_le_mul_of_nonneg_left (T.upper_child i w)
          (mul_nonneg hC (pow_nonneg T.β_pos.le n))).trans_eq (by rw [pow_succ]; ring)
      · intro i
        rw [(exact_alignment T hy i).1,sub_self,norm_zero]
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one T.β_pos.le T.β_lt).const_mul C).mul_const ‖z‖
  rw [mul_zero,zero_mul] at hl
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  exact ge_of_tendsto hl (Eventually.of_forall (fun n => hh n x z hx))

theorem strict_modulus {x : V} (hx : x≠0) : ‖T.F x‖ < 1 := by
  by_contra! hn
  have h := (T.bounded x).antisymm hn
  have hu (n : ℕ) : ‖T.F (n • x)‖=1 := by
    induction n with
    | zero => rw [zero_smul,T.normalized,norm_one]
    | succ n ih =>
      rw [succ_nsmul,add_comm,exact_period T h,norm_mul,h,ih,one_mul]
  obtain ⟨q,hq,hgap⟩ := T.gap
  obtain ⟨n,hn⟩ := exists_nat_ge (1/‖x‖)
  have hl : 1 ≤ ‖n • x‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp hn
  exact hq.not_ge ((hu n).ge.trans (hgap _ hl))

theorem continuous_F : Continuous T.F := by
  obtain ⟨M,hM,hm⟩ := T.regular
  apply LipschitzWith.continuous (K:=⟨M,hM⟩)
  exact LipschitzWith.of_dist_le_mul (fun x y => by
    rw [dist_eq_norm,dist_eq_norm]
    exact hm x y)

variable [FiniteDimensional ℝ V]

theorem gap_away {a : ℝ} (ha : 0<a) : ∃ q < (1:ℝ), ∀ z, a ≤ ‖z‖ → ‖T.F z‖ ≤ q := by
  haveI := FiniteDimensional.proper ℝ V
  let s := closedBall (0:V) 1 ∩ {z | a ≤ ‖z‖}
  have hc : IsCompact s := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨q,hq,h⟩ := T.gap
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hs (continuous_F T).norm.continuousOn
    refine ⟨max q ‖T.F x‖,max_lt hq (strict_modulus T (norm_pos_iff.mp (ha.trans_le hx.2))),
      fun z hz => ?_⟩
    rcases le_total 1 ‖z‖ with h₁|h₁
    · exact (h z h₁).trans (le_max_left _ _)
    exact (hm (show z ∈ s from ⟨mem_closedBall_zero_iff.mpr h₁,hz⟩)).trans (le_max_right _ _)
  · refine ⟨q,hq,fun z hz => h z ?_⟩
    by_contra! hl
    exact hs ⟨z,mem_closedBall_zero_iff.mpr hl.le,hz⟩

end PeakLink
