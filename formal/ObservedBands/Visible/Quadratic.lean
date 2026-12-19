import ObservedBands.Visible.Pair

/-! The L² norm against the singular probability as a quadratic
form with entries given by the weighted Fourier transforms. -/

noncomputable section
namespace Visible
open MeasureTheory Real Set Finset PeakFlat.LowPassSchwartz
open scoped ComplexConjugate

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I]

def signal (w : I → ℝ) (ξ : I → V) (f : I → V → ℂ) (x : V) :=
  ∑ i, (w i:ℂ)*f i x*phase (ξ i) x

theorem signal_square (w : I → ℝ) (ξ : I → V) (f : I → V → ℂ) (x : V) :
    (↑(‖signal w ξ f x‖^2):ℂ) = ∑ i, ∑ j, (↑(w i*w j):ℂ) *
      (pair (f i) (f j) x * phase (ξ i-ξ j) x) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,signal,map_sum]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg,phase_add,phase_neg,pair,map_mul,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

variable [MeasurableSpace V] [BorelSpace V] {ν : Measure V} [IsProbabilityMeasure ν]
  {K : Set V}

def power (ν : Measure V) (w : I → ℝ) (ξ : I → V) (f : I → V → ℂ) :=
  ∫ x, ‖signal w ξ f x‖^2 ∂ν

theorem expand_power (w : I → ℝ) (ξ : I → V) (f : I → V → ℂ) {g : I → ℝ}
    (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (hf : ∀ i, Amplitude K (f i) (g i)) :
    (↑(power ν w ξ f):ℂ) = ∑ i, ∑ j, (↑(w i*w j):ℂ) *
      transform ν (pair (f i) (f j)) (ξ i-ξ j) := by
  let H (i j : I) (x : V) := (↑(w i*w j):ℂ) *
      (pair (f i) (f j) x * phase (ξ i-ξ j) x)
  have hi (i j : I) : Integrable (H i j) ν :=
    (integrable_amplitude ν (pair_control (hf i) (hf j)) hc ha _).const_mul _
  have hk (i : I) : Integrable (fun x => ∑ j, H i j x) ν :=
    integrable_finset_sum _ fun j _ => hi i j
  rw [power,←integral_complex_ofReal]
  simp_rw [signal_square]
  rw [integral_finset_sum _ fun i _ => hk i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => hi i j]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

theorem power_bound {w : I → ℝ} {ξ : I → V} {f : I → V → ℂ} {g : I → ℝ}
    {G : Finset V} {R δ a b : ℝ}
    (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (hd : 0≤δ) (hs : SmallAt ν K G R δ)
    (hw : ∀ i, 0≤w i) (h₁ : ∑ i, w i≤a) (h₂ : UnitCap w ξ b)
    (hξ : ∀ i j, ‖ξ i-ξ j‖≤R) (hf : ∀ i, Amplitude K (f i) (g i)) :
    power ν w ξ f ≤ 2*(a*δ+G.card*(2*b))*∑ i, w i*(g i)^2 := by
  have hn : 0≤power ν w ξ f := integral_nonneg fun _ => sq_nonneg _
  have he : power ν w ξ f = ‖(↑(power ν w ξ f):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  rw [he,expand_power w ξ f hc ha hf]
  apply TangentBands.bilinear w (fun i j => majorant G δ (ξ i-ξ j)) g _ hw
  · exact fun _ _ => mul_nonneg (by norm_num) (add_nonneg hd (hits_nonneg _ _))
  · exact fun _ _ => majorant_symm _ _ _ _
  · exact row_bound G hw h₁ hd h₂
  · exact fun i j => pair_bound ha (hf i) (hf j) hd hs (hξ i j)

end Visible
