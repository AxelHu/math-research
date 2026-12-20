import SparseReturns.Circle
import SparseReturns.Endpoint

/-!
# Fourier endpoint from the section estimates of Preprint 224

The laws, the Fourier coefficient, the grid entropy and the irrational
part all belong to the same probability. There is no gap hypothesis.
-/

open Real MeasureTheory Filter Topology FibreEntropy

namespace SparseReturns
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k L : ℕ → ℕ} {t : ℕ → ℝ} {η : ℝ} {b₀ B : ℕ}

theorem fourier_rays (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hsec : SectionEstimates) (ht : Tendsto t atTop atTop)
    (hd : ∀ j, defect μ (k j) ≤ exp (-(t j))) :
    RayConcentration μ k t := by
  intro A hA
  let σ := 1 / (2+2*A)
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : σ < 1 := by
    unfold σ
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have ha : 0 < 1 - A*σ := by
    unfold σ
    rw [← mul_div_assoc]
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨C,hC,h⟩ := circle_estimates h₂ h₃ hsec hs hs'
  have hlim : Tendsto (fun j => C*5^σ * exp (-((1-A*σ)*t j))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop ha)).const_mul (C*5^σ)
  have hl : Tendsto (fun j => μ.real (gridNear (A*t j) (k j))ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [ht.eventually_ge_atTop 0] with j hj
    refine (h (k j) (A*t j) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hd j) (by positivity : 0 ≤ C*(5*exp (A*t j))^σ)).trans
      (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_mul,
      ← mul_assoc, mul_assoc (C*5^σ), ← exp_add]
    ring_nf
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub hl
  simpa only [measureReal_compl (gridNear_measurable _ _),probReal_univ,
    sub_sub_cancel,sub_zero] using hh

def depth (μ : Measure ℝ) (k : ℕ) := -log (defect μ k)

omit [IsProbabilityMeasure μ] in
theorem depth_bound (j : ℕ) : defect μ j ≤ exp (-(depth μ j)) := by
  unfold depth
  rw [neg_neg]
  rcases le_or_gt (defect μ j) 0 with h|h
  · exact h.trans (exp_pos _).le
  · rw [Real.exp_log h]

theorem fourier_endpoint (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hsec : SectionEstimates) (hi : 0 < μ.real irr)
    (hk : ∀ j, 0 < k j) (hcop : ∀ j, (k j).Coprime 6)
    (hL : ∀ j, 4*k j ≤ L j)
    (ht : Tendsto (fun j => depth μ (k j)) atTop atTop)
    (he : 0 < η) (hg : OrbitGrowth η b₀ k) :
    Tendsto (fun j => gridEntropy μ (L j)/depth μ (k j)) atTop atTop :=
  entropy_endpoint h₂ h₃ hi hk hcop hL ht
    (fourier_rays h₂ h₃ hsec ht (fun j => depth_bound (k j))) he hg

theorem fourier_support (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hsec : SectionEstimates) (hi : 0 < μ.real irr)
    (hk : ∀ j, 0 < k j) (hcop : ∀ j, (k j).Coprime 6)
    (hL : ∀ j, 4*k j ≤ L j)
    (ht : Tendsto (fun j => depth μ (k j)) atTop atTop)
    (hB : 0 < B) (hp : ∀ j, ∀ p ∈ (k j).primeFactors, p ∣ 2^B-1) :
    Tendsto (fun j => gridEntropy μ (L j)/depth μ (k j)) atTop atTop :=
  support_endpoint h₂ h₃ hi hk hcop hL ht
    (fourier_rays h₂ h₃ hsec ht (fun j => depth_bound (k j))) hB hp

theorem finite_support_fourier (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hsec : SectionEstimates) (hi : 0 < μ.real irr)
    (hk : ∀ j, 0 < k j) (hcop : ∀ j, (k j).Coprime 6)
    (hL : ∀ j, 4*k j ≤ L j)
    (ht : Tendsto (fun j => depth μ (k j)) atTop atTop)
    (S : Finset ℕ) (hs : ∀ j, (k j).primeFactors ⊆ S) :
    Tendsto (fun j => gridEntropy μ (L j)/depth μ (k j)) atTop atTop := by
  let B := ∏ p ∈ S, max 1 p.totient
  have hB : 0 < B :=
    Finset.prod_pos (fun _ _ => lt_of_lt_of_le (by decide) (le_max_left _ _))
  apply fourier_support h₂ h₃ hsec hi hk hcop hL ht hB
  intro j p hp
  have hpd := Nat.mem_primeFactors.mp hp
  have hc : Nat.Coprime 2 p :=
    ((hcop j).of_dvd_left hpd.2.1).symm.of_dvd_left (by decide)
  have hφ : 1 ≤ p.totient := Nat.totient_pos.mpr hpd.1.pos
  have hd : p.totient ∣ B := by
    have h := Finset.dvd_prod_of_mem (fun r : ℕ => max 1 r.totient) (hs j hp)
    change max 1 p.totient ∣ B at h
    rwa [max_eq_right hφ] at h
  obtain ⟨r,hr⟩ := hd
  have he := (Nat.ModEq.pow_totient hc).pow r
  rw [one_pow,← pow_mul,← hr] at he
  have he' := Nat.ModEq.sub (Nat.one_le_pow B 2 (by decide)) (by decide : 1 ≤ 1)
    he (Nat.ModEq.refl 1)
  rw [Nat.sub_self] at he'
  exact Nat.modEq_zero_iff_dvd.mp he'

end
end SparseReturns
