import PeakCoeff.Link.ShiftRecursion

/-! The near-peak profile for arbitrary offsets. The estimate is
uniform in both time indices and has the actual r^(n-m) coefficient
of the displacement. This proof is a deterministic induction. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge PeakFlat.DiscreteClockWords
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)
  [Fintype (K P.C.time)] {v : peakSpace T} {i₀ : I}
  (H : Gauge P.duration P.rot (P.value v) (P.edge v) T.θ i₀)

theorem shift_budget {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x z, ‖T.correlation x z‖ ≤ C*‖z‖)
    (m n : ℕ) (hm : m ≤ n) (k : K P.C.time) (z : V) :
    let r := P.S.scale P.step
    let B := C/r^P.width
    P.profileError H n k z ≤ B*r^(n-m)*‖z‖ + H.M*H.σ^(m/H.D) +
      T.θ*H.B*(H.q^m-H.q^n) := by
  let r := P.S.scale P.step
  let B := C/r^P.width
  have hr : 0 < r := P.S.pos P.step
  have hr₁ : r < 1 := P.step_lt
  have hB : 0 ≤ B := div_nonneg hC (pow_pos hr _).le
  induction n using Nat.strong_induction_on generalizing k z with
  | h n ih =>
    by_cases hw : n-m ≤ P.width
    · refine (profile_base T hc _ z _ (H.value n k)).trans ?_
      refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) ?_
      · have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁.le hw) hB
        have he : B*r^P.width=C := div_mul_cancel₀ _ (pow_pos hr _).ne'
        rw [he] at h
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one H.σ_pos.le H.σ_lt.le
          (Nat.div_le_div_right hm)) H.M_nonneg
      · exact mul_nonneg (mul_nonneg T.θ_pos.le H.B_nonneg)
          (sub_nonneg.mpr (pow_le_pow_of_le_one H.q_pos.le H.q_lt.le hm))
    have hn : 0<n := by omega
    have hd (i) : P.duration i ≤ n := by have := P.duration_le i; omega
    let A := B*r^(n-m)*‖z‖ + H.M*H.σ^(m/H.D) + T.θ*H.B*(H.q^m-H.q^(n-1))
    have hA (i : I) : P.profileError H (n-P.duration i) (P.rot i k) (T.L i z) ≤ A := by
      have hl := P.duration_le i
      have hp := P.duration_pos i
      have ht : m ≤ n-P.duration i := by omega
      refine (ih (n-P.duration i) (by omega) ht (P.rot i k) (T.L i z)).trans ?_
      have he : B*r^(n-P.duration i-m)*‖T.L i z‖=B*r^(n-m)*‖z‖ := by
        rw [T.ratio,P.letter_ratio]
        change B*r^(n-P.duration i-m)*(r^P.duration i*‖z‖)=_
        rw [← mul_assoc,mul_assoc B,← pow_add,show n-P.duration i-m+P.duration i=n-m by omega]
      refine add_le_add (add_le_add he.le le_rfl) ?_
      exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
        (pow_le_pow_of_le_one H.q_pos.le H.q_lt.le (show n-P.duration i ≤ n-1 by omega)))
        (mul_nonneg T.θ_pos.le H.B_nonneg)
    refine (P.propagate H n k z hn hd hA).trans ?_
    have he := H.step_budget (u:=n-1) (t:=1) one_pos
    rw [Nat.sub_add_cancel hn] at he
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he T.θ_pos.le)).trans_eq ?_
    dsimp only [A,B,r]
    ring

theorem uniform_shift :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m n : ℕ, m ≤ n → ∀ (k : K P.C.time) (z : V),
      P.profileError H n k z ≤ B*P.S.scale P.step^(n-m)*‖z‖ +
        H.M*H.σ^(m/H.D) + T.θ*H.B*H.q^m := by
  obtain ⟨C,hC,hc⟩ := T.initial_correlation
  refine ⟨C/P.S.scale P.step^P.width,div_nonneg hC (pow_pos (P.S.pos _) _).le,?_⟩
  intro m n hm k z
  exact (P.shift_budget H hC hc m n hm k z).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg H.q_pos.le _))
      (mul_nonneg T.θ_pos.le H.B_nonneg)))

end PeakLink.Presentation
