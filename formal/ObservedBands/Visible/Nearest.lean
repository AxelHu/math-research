import ObservedBands.Visible.Grid
import ObservedBands.Visible.Chord

/-! Choose representatives in the support itself. This avoids
any extension of the amplitude off the support of the measure. -/

noncomputable section
namespace Visible
open Real Set Finset PeakFlat.LowPassSchwartz

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
  {N : ℕ} {Q τ : ℝ} {K : Set V}

theorem sample_continuous (b : OrthonormalBasis ι ℝ V) (τ : ℝ) (i : ι) :
    Continuous (fun x => sample b τ x i) := by
  unfold sample phase
  fun_prop

theorem node_error {x y u : ℂ} :
    ‖x-y‖^2 ≤ 2*‖x-u‖^2 + 2*‖y-u‖^2 := by
  have hh : ‖x-y‖ ≤ ‖x-u‖+‖y-u‖ := by
    simpa only [dist_eq_norm] using dist_triangle_right x y u
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (‖x-u‖-‖y-u‖)]

theorem nearest (b : OrthonormalBasis ι ℝ V) (ht : 0<τ) (hQ : 4*τ*Q≤1)
    (hc : IsCompact K) (he : K.Nonempty) (hb : ∀ x∈K, ‖x‖≤Q) (k : ι → Fin N) :
    ∃ y∈K, ∀ x∈K, (4*τ)^2*‖x-y‖^2 ≤ 4*deviation (sample b τ x) k := by
  have hv : Continuous (fun x => deviation (sample b τ x) k) := by
    unfold deviation error
    unfold sample phase
    fun_prop
  obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn he hv.continuousOn
  refine ⟨y,hy,fun x hx => (sample_distance b ht hQ (hb x hx) (hb y hy)).trans ?_⟩
  have hxy : deviation (sample b τ y) k ≤ deviation (sample b τ x) k := hm hx
  calc
    _ ≤ 2*deviation (sample b τ x) k+2*deviation (sample b τ y) k := by
      unfold deviation error
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_le_sum fun i _ => node_error
    _ ≤ _ := by linarith only [hxy]

variable [DecidableEq ι]

theorem distance_average (b : OrthonormalBasis ι ℝ V) (ht : 0<τ) (hN : 0<N)
    (x : V) (y : (ι → Fin N) → V)
    (hy : ∀ k, (4*τ)^2*‖x-y k‖^2 ≤ 4*deviation (sample b τ x) k) :
    ∑ k, density (sample b τ x) k*‖x-y k‖ ≤
      Real.sqrt (Fintype.card ι / ((N:ℝ)*τ^2)) := by
  let z := sample b τ x
  let a (k : ι → Fin N) := Real.sqrt (density z k)
  have hz := sample_unit b τ x
  have ha (k : ι → Fin N) : a k^2=density z k := Real.sq_sqrt (density_nonnegative _ _)
  have h₀ : ∑ k, a k^2=1 := by simp_rw [ha]; exact density_one hN hz
  have h₁ : ∑ k, (a k*‖x-y k‖)^2 ≤ Fintype.card ι / ((N:ℝ)*τ^2) := by
    apply le_of_mul_le_mul_left _ (show 0<(4*τ)^2 by positivity)
    calc
      _ ≤ 4*∑ k : ι → Fin N, density z k*deviation z k := by
        rw [mul_sum,mul_sum]
        refine sum_le_sum fun k _ => ?_
        rw [mul_pow (a k),ha]
        linarith only [mul_le_mul_of_nonneg_left (hy k) (density_nonnegative z k)]
      _ ≤ 4*(Fintype.card ι * (4/(N:ℝ))) :=
        mul_le_mul_of_nonneg_left (mean_deviation hN hz) (by norm_num)
      _ = _ := by field_simp
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ a (fun k => a k*‖x-y k‖)
  rw [h₀,sqrt_one,one_mul] at hh
  simp_rw [←mul_assoc,←sq,ha] at hh
  exact hh.trans (Real.sqrt_le_sqrt h₁)

end Visible
