import ThreeIndicators.Witness

/-! Taking the supremum over probability spaces preserves the strict loss
because the explicit clock bound is uniform in those spaces. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

def attainable (x y z : ℝ) : Set ℝ :=
  {r | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (T U V : Set Ω),
    IsProbabilityMeasure μ ∧ MeasurableSet T ∧ MeasurableSet U ∧ MeasurableSet V ∧
    0 < sSup (assignments μ x y z T U V) ∧ r = ratio μ x y z T U V}

def K (x y z : ℝ) : ℝ := sSup (attainable x y z)

variable {x y z : ℝ}

theorem attainable_nonempty (hz : 0 < z) (x y : ℝ) : (attainable x y z).Nonempty := by
  obtain ⟨μ,k,hμ,hk,hm⟩ := probability_witness
  letI := hμ
  have h := maximum_bound μ x y z test₁_measurable test₂_measurable test₃_measurable
  simp only [hm,assignmentBound,rotate_optimal] at h
  refine ⟨_,Fin 7,inferInstance,μ,test₁,test₂,test₃,hμ,test₁_measurable,test₂_measurable,
    test₃_measurable,?_,rfl⟩
  apply lt_of_lt_of_le _ h.ijk
  apply add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact pow_pos (mul_pos hz (mul_pos hk masses_positive.1)) _

theorem ratio_clock_upper (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    clock x y z / 3 ∈ upperBounds (attainable x y z) := by
  rintro _ ⟨Ω,mΩ,μ,T,U,V,hμ,hT,hU,hV,hd,rfl⟩
  letI := hμ
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3),mul_comm]
  exact ratio_le_clock hx hy hz hT hU hV hd

theorem K_clock (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 3*K x y z ≤ clock x y z := by
  have h := csSup_le (attainable_nonempty hz x y) (ratio_clock_upper hx hy hz)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3),mul_comm] at h
  exact h

theorem K_bound (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) :
    3*K x y z ≤ gain - chi * penalty x y z :=
  (K_clock ((hz.trans_le hyz).trans_le hxy) (hz.trans_le hyz) hz).trans (clock_bound hz hyz hxy)

theorem K_strict (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) (hne : z < x) :
    3*K x y z < gain - chi * penalty x y z :=
  lt_of_le_of_lt (K_clock ((hz.trans_le hyz).trans_le hxy) (hz.trans_le hyz) hz)
    (clock_strict hz hyz hxy hne)

theorem equal_height_maximum (hx : 0 < x) : IsGreatest (attainable x x x) (gain/3) := by
  constructor
  · obtain ⟨μ,k,hμ,hk,hm⟩ := probability_witness
    letI := hμ
    refine ⟨Fin 7,inferInstance,μ,test₁,test₂,test₃,hμ,test₁_measurable,test₂_measurable,
      test₃_measurable,?_,?_⟩
    · rw [optimal_supremum test₁_measurable test₂_measurable test₃_measurable hm]
      exact mul_pos (pow_pos (mul_pos hx hk) _) gain_pos
    · linarith only [optimal_ratio hx test₁_measurable test₂_measurable test₃_measurable hk hm]
  · intro r hr
    have hb := ratio_clock_upper hx hx hx hr
    have hc := clock_bound hx le_rfl le_rfl
    have hp : penalty x x x = 0 := by simp [penalty,div_self hx.ne']
    rw [hp,mul_zero,sub_zero] at hc
    exact hb.trans (div_le_div_of_nonneg_right hc (by norm_num))

theorem K_equal (hx : 0 < x) : K x x x = gain/3 :=
  (equal_height_maximum hx).csSup_eq

theorem K_strict_gain (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) (hne : z < x) :
    K x y z < gain/3 := by
  have hq := mul_nonneg (show 0 ≤ chi by linarith only [chi_lb]) (penalty_nonnegative x y z)
  linarith only [K_strict hz hyz hxy hne,hq]

end ThreeIndicators
