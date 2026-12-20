import DeathKernels.Positive

/-! Characterization from the stochastic commutation identity alone.
Neither finite row support nor commutation at other times is assumed. -/

noncomputable section
namespace DeathKernels.Rates

variable (R : Rates)

theorem newton_stochastic_iff (a : ℕ → ℝ) :
    Stochastic (R.newton a) ↔ a 0 = 1 ∧ R.CompletelyMonotone a := by
  rw [stochastic_iff (R.newton_lower a), nonneg_iff]
  simp only [newton_mass, forall_const]
  exact and_comm

theorem newton_commutes (a : ℕ → ℝ) (t : ℝ) :
    CommutesViaSums (R.transition t) (R.newton a) := by
  apply (via_sums_iff (R.transition_lower _) (R.newton_lower _)).mpr
  exact commutant_abelian R.lower R.simple (R.transition_lower _) (R.newton_lower _)
    (R.transition_commutes t) (R.commutes_newton a)

theorem positive_time {t : ℝ} (ht : 0 < t) (K : Kernel) :
    Stochastic K ∧ CommutesViaSums (R.transition t) K ↔
      ∃ a : ℕ → ℝ, a 0 = 1 ∧ R.CompletelyMonotone a ∧ K = R.newton a := by
  constructor
  · rintro ⟨hk, he⟩
    have hl := lower_of_commutes (R.transition_lower t) (R.transition_stochastic ht.le)
      (fun i j hij => R.transition_pos i j hij.le t ht) hk he
    have hc := (via_sums_iff (R.transition_lower t) hl).mp he
    have hg := commutant_abelian (R.transition_lower t) (R.transition_simple ht)
      R.lower hl (R.transition_commutes t).symm hc
    have e := (R.classification hl).mp hg
    have hn := (R.newton_stochastic_iff _).mp (show Stochastic (R.newton (diag K)) from Eq.mp (congrArg Stochastic e) hk)
    exact ⟨diag K, hn.1, hn.2, e⟩
  · rintro ⟨a,h0,ha,rfl⟩
    exact ⟨(R.newton_stochastic_iff _).mpr ⟨h0,ha⟩, R.newton_commutes a t⟩

theorem all_times {t : ℝ} (ht : 0 < t) {K : Kernel}
    (hk : Stochastic K) (he : CommutesViaSums (R.transition t) K) (s : ℝ) :
    CommutesViaSums (R.transition s) K := by
  obtain ⟨a,_,_,rfl⟩ := (R.positive_time ht K).mp ⟨hk,he⟩
  exact R.newton_commutes a s

end DeathKernels.Rates
