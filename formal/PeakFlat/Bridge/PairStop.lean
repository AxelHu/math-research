import PeakFlat.Bridge.PeakSystem

/-! Parallel descent of two frequencies. At every step the same letter
can be chosen for both points without decreasing the sum of moduli. -/

noncomputable section
namespace PeakBridge.PeakSystem
open Filter Topology Finset

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : PeakSystem I V)

def pairValue (x y : V) := ‖T.F x‖+‖T.F y‖

theorem pair_step (x y : V) :
    ∃ i, T.pairValue x y ≤ T.pairValue (T.L i x) (T.L i y) := by
  haveI := T.nonempty
  have h : (∑ i, T.p i*T.pairValue x y) ≤
      ∑ i, T.p i*T.pairValue (T.L i x) (T.L i y) := by
    rw [← sum_mul,T.mass,one_mul]
    simp only [pairValue,mul_add,sum_add_distrib]
    exact add_le_add (T.subharmonic x) (T.subharmonic y)
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i,le_of_mul_le_mul_left hi (T.p_pos i)⟩

theorem pair_steps {B : ℝ} (n : ℕ) (x y : V) (hd : 1 ≤ ‖x-y‖)
    (hr : B*‖x-y‖ ≤ ‖x‖) :
    ∃ u v : V, 1 ≤ ‖u-v‖ ∧ B*‖u-v‖ ≤ ‖u‖ ∧ T.pairValue x y ≤ T.pairValue u v ∧
      (‖u-v‖ ≤ 1/T.a ∨ ‖u-v‖ ≤ T.β^n*‖x-y‖) := by
  induction n generalizing x y with
  | zero => exact ⟨x,y,hd,hr,le_rfl,Or.inr (by simp)⟩
  | succ n ih =>
    rcases le_or_gt ‖x-y‖ (1/T.a) with h|h
    · exact ⟨x,y,hd,hr,le_rfl,Or.inl h⟩
    obtain ⟨i,hi⟩ := T.pair_step x y
    have hc : 1 ≤ ‖T.L i x - T.L i y‖ := by
      rw [← map_sub]
      exact ((div_lt_iff₀' T.a_pos).mp h).le.trans (T.lower_child i _)
    have hb : B*‖T.L i x-T.L i y‖ ≤ ‖T.L i x‖ := by
      rw [← map_sub,T.ratio,T.ratio,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hr (T.a_pos.le.trans (T.lower i))
    obtain ⟨u,v,hd',hr',hpair,hend⟩ := ih _ _ hc hb
    refine ⟨u,v,hd',hr',hi.trans hpair,hend.imp_right (fun h' => h'.trans ?_)⟩
    rw [← map_sub,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.upper_child i _) (pow_nonneg T.β_pos.le n)

theorem pair_stop {B : ℝ} (x y : V) (hd : 1 ≤ ‖x-y‖) (hr : B*‖x-y‖ ≤ ‖x‖) :
    ∃ u v : V, 1 ≤ ‖u-v‖ ∧ ‖u-v‖ ≤ 1/T.a ∧ B*‖u-v‖ ≤ ‖u‖ ∧
      T.pairValue x y ≤ T.pairValue u v := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one T.β_pos.le T.β_lt).mul_const ‖x-y‖
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := T.pair_steps n x y hd hr
  exact ⟨u,v,h₁,h₄.resolve_right (fun h => (not_lt.mpr h₁) (lt_of_le_of_lt h hn)),h₂,h₃⟩

end PeakBridge.PeakSystem
