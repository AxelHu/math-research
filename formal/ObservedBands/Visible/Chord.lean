import ObservedBands.Visible.Sparse

/-! Small Fourier characters separate points quantitatively on
a compact ball. The constants hold in every finite dimension. -/

noncomputable section
namespace Visible
open Real PeakFlat.LowPassSchwartz
open scoped RealInnerProductSpace

theorem small_chord {u : ℝ} (hu : |u|≤1/2) :
    4*|u|≤‖Complex.exp ((↑(2*π*u):ℂ)*Complex.I)-1‖ := by
  have hp := pi_pos
  have hh : |π*u|≤π/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le]
  have he : (2/π)*|π*u|≤|sin (π*u)| := by
    rcases le_total 0 (π*u) with h|h
    · rw [abs_of_nonneg h] at hh ⊢
      exact (Real.mul_le_sin h hh).trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hh ⊢
      have hw := Real.mul_le_sin (neg_nonneg.mpr h) hh
      rw [sin_neg] at hw
      exact hw.trans (neg_le_abs _)
  rw [abs_mul,abs_of_pos hp,←mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*u/2=π*u by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [he]

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι]

theorem phase_distance (v x y : V) :
    ‖phase v x-phase v y‖=‖phase v (x-y)-1‖ := by
  have he : phase v (x-y)*phase v y=phase v x := by
    unfold phase
    rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add,inner_sub_left]
    ring_nf
  calc
    _ = ‖(phase v (x-y)-1)*phase v y‖ := by rw [sub_mul,he,one_mul]
    _ = _ := by rw [norm_mul,phase_norm,mul_one]

def sample (b : OrthonormalBasis ι ℝ V) (τ : ℝ) (x : V) (i : ι) :=
  phase (τ • b i) x

theorem sample_unit (b : OrthonormalBasis ι ℝ V) (τ : ℝ) (x : V) (i : ι) :
    ‖sample b τ x i‖=1 := phase_norm _ _

theorem sample_lower (b : OrthonormalBasis ι ℝ V) {τ Q : ℝ}
    (ht : 0<τ) (hQ : 4*τ*Q≤1) {x y : V} (hx : ‖x‖≤Q) (hy : ‖y‖≤Q) (i : ι) :
    4*τ*|⟪x-y,b i⟫| ≤ ‖sample b τ x i-sample b τ y i‖ := by
  have hh := abs_real_inner_le_norm (x-y) (b i)
  rw [b.norm_eq_one,mul_one] at hh
  have hl : |τ*⟪x-y,b i⟫|≤1/2 := by
    rw [abs_mul,abs_of_pos ht]
    have h : |⟪x-y,b i⟫| ≤ Q+Q := hh.trans ((norm_sub_le x y).trans (add_le_add hx hy))
    linarith only [hQ,mul_le_mul_of_nonneg_left h ht.le]
  have he := small_chord hl
  rw [abs_mul,abs_of_pos ht,←mul_assoc] at he
  rw [sample,sample,phase_distance,phase,real_inner_smul_right]
  exact he

theorem sample_distance (b : OrthonormalBasis ι ℝ V) {τ Q : ℝ}
    (ht : 0<τ) (hQ : 4*τ*Q≤1) {x y : V} (hx : ‖x‖≤Q) (hy : ‖y‖≤Q) :
    (4*τ)^2*‖x-y‖^2 ≤ ∑ i, ‖sample b τ x i-sample b τ y i‖^2 := by
  rw [←b.sum_sq_inner_left, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←sq_abs ⟪x-y,b i⟫,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (sample_lower b ht hQ hx hy i) _

end Visible
