import PeakFlat.Bridge.PeakSystem

/-! A high extremizer determines the Fourier profile at bounded offsets.
Iterate the equation to a fixed finite depth, chosen before taking the
frequency to infinity. -/

noncomputable section
namespace PeakBridge.PeakSystem
open Filter Topology Finset

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : PeakSystem I V)

def correlation (x z : V) := T.F (x+z) - T.F x*T.F z

theorem initial_correlation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z, ‖T.correlation x z‖ ≤ C*‖z‖ := by
  obtain ⟨M,hM,H⟩ := T.regular
  refine ⟨2*M,by positivity,fun x z => ?_⟩
  have h1 := H (x+z) x
  rw [add_sub_cancel_left] at h1
  have h2 := H z 0
  rw [T.normalized,sub_zero] at h2
  have h3 : ‖T.F x - T.F x*T.F z‖ ≤ M*‖z‖ := by
    rw [show T.F x-T.F x*T.F z=T.F x*(1-T.F z) by ring,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (T.bounded _)).trans h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T.F x) _).trans (by linarith only [h1,h3])

theorem correlation_step (x z : V) {A ε : ℝ}
    (hA : ∀ i, ‖T.correlation (T.L i x) (T.L i z)‖ ≤ A)
    (hε : ∀ i, ‖T.c i x*T.F (T.L i x)-T.F x‖ ≤ ε) :
    ‖T.correlation x z‖ ≤ A+ε := by
  let e (i : I) := T.c i x*T.F (T.L i x) - T.F x
  let v (i : I) := (T.p i:ℂ)*T.c i z*
    (T.c i x*T.correlation (T.L i x) (T.L i z)+e i*T.F (T.L i z))
  have hv : T.correlation x z = ∑ i, v i := by
    unfold correlation
    rw [← T.eqn (x+z),← T.eqn z,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [T.char_add,map_add]
    unfold v e correlation
    ring
  rw [hv]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, T.p i*(A+ε) := by
      refine sum_le_sum (fun i _ => ?_)
      unfold v
      rw [norm_mul,norm_mul,T.char_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (T.p_pos _)]
      apply mul_le_mul_of_nonneg_left _ (T.p_pos i).le
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,T.char_unit,one_mul]
      exact add_le_add (hA i) ((mul_le_of_le_one_right (norm_nonneg _) (T.bounded _)).trans (hε i))
    _ = _ := by rw [← sum_mul,T.mass,one_mul]

theorem finite_correlation {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x z, ‖T.correlation x z‖ ≤ C*‖z‖) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ x, R ≤ ‖x‖ → T.θ-δ ≤ ‖T.F x‖ → ∀ z,
      ‖T.correlation x z‖ ≤ C*T.β^N*‖z‖+ε := by
  induction N generalizing ε with
  | zero =>
    refine ⟨0,1,one_pos,fun x _ _ z => ?_⟩
    rw [pow_zero,mul_one]
    exact (h x z).trans (le_add_of_nonneg_right hε.le)
  | succ N ih =>
    obtain ⟨S,η,hη,H⟩ := ih (half_pos hε)
    obtain ⟨R,δ,hδ,E⟩ := T.edge_control (lt_min hη (half_pos hε))
    refine ⟨max R (S/T.a),δ,hδ,fun x hx hX z => ?_⟩
    obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
    have he := E x hx₁ hX
    have hA (i : I) : ‖T.correlation (T.L i x) (T.L i z)‖ ≤
        C*T.β^(N+1)*‖z‖+ε/2 := by
      have hi := H _ (((div_le_iff₀' T.a_pos).mp hx₂).trans (T.lower_child i x))
        ((sub_le_sub_left (min_le_left _ _) _).trans (he i).2) (T.L i z)
      refine hi.trans (add_le_add ?_ le_rfl)
      have hh := mul_le_mul_of_nonneg_left (T.upper_child i z)
        (mul_nonneg hC (pow_nonneg T.β_pos.le N))
      exact hh.trans_eq (by rw [pow_succ]; ring)
    refine (T.correlation_step x z hA (fun i => (he i).1.trans (min_le_right _ _))).trans_eq ?_
    ring

theorem bounded_correlation (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ x, R ≤ ‖x‖ → T.θ-δ ≤ ‖T.F x‖ → ∀ z, ‖z‖ ≤ K →
      ‖T.correlation x z‖ ≤ ε := by
  obtain ⟨C,hC,h⟩ := T.initial_correlation
  have hn := (tendsto_pow_atTop_nhds_zero_of_lt_one T.β_pos.le T.β_lt).const_mul C
  have ht := hn.mul_const K
  rw [mul_zero,zero_mul] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  change C*T.β^N*K < ε/2 at hN
  obtain ⟨R,δ,hδ,H⟩ := T.finite_correlation hC h N (half_pos hε)
  refine ⟨R,δ,hδ,fun x hx hX z hz => (H x hx hX z).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hz (mul_nonneg hC (pow_nonneg T.β_pos.le N))
  linarith only [hh,hN]

end PeakBridge.PeakSystem
