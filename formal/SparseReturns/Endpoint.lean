import SparseReturns.ShortEntropy
import SparseReturns.PrimeSupport

/-!
# The entropy endpoint for unrestricted gaps

The analytic input is concentration on each fixed exponential scale.
The conclusion is divergence of entropy divided by the return depth.
-/

open Real MeasureTheory Filter Topology TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k L : ℕ → ℕ} {t : ℕ → ℝ} {η : ℝ} {b₀ B : ℕ}

/-- Every sufficiently large divisor has at least a power's worth of orbit points. -/
def OrbitGrowth (η : ℝ) (b₀ : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ j d : ℕ, d ∣ k j → 2^b₀ ≤ d → ∀ y : ℝ, Exact d y →
    ∃ N, exp (η*log d) ≤ (orbit y N).card

def RayConcentration (μ : Measure ℝ) (k : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    Tendsto (fun j => μ.real (gridNear (A*t j) (k j))) atTop (𝓝 1)

theorem entropy_endpoint (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hi : 0 < μ.real irr)
    (hk : ∀ j, 0 < k j) (hcop : ∀ j, (k j).Coprime 6)
    (hL : ∀ j, 4*k j ≤ L j)
    (ht : Tendsto t atTop atTop)
    (hc : RayConcentration μ k t)
    (he : 0 < η) (hg : OrbitGrowth η b₀ k) :
    Tendsto (fun j => gridEntropy μ (L j)/t j) atTop atTop := by
  let p := μ.real irr / 2
  have hp : 0 < p := by unfold p; linarith
  have hp' : p < μ.real irr := by unfold p; linarith
  obtain ⟨b₁,hb₁⟩ := exists_nat_gt (16 / η)
  have h₁ : Tendsto (fun j => μ.real (gridNear (t j) (k j))) atTop (𝓝 1) := by
    simpa only [one_mul] using hc 1 (by norm_num)
  obtain ⟨b,hb,hcheap⟩ := short_entropy h₂ hk ht h₁ (max b₀ b₁)
    (show (0:ℝ) < p*η/128 by positivity)
  have h₀ := (le_max_left _ _).trans hb
  have hbη : 16 ≤ b*η := by
    have hu : (b₁:ℝ) ≤ b := Nat.cast_le.mpr ((le_max_right _ _).trans hb)
    exact (div_le_iff₀ he).mp (hb₁.le.trans hu)
  have hcost : 64 * gridEntropy μ (2^b) / (b*η) ≤ p/2 := by
    apply (div_le_iff₀ (by linarith : 0 < b*η)).mpr
    linarith
  refine tendsto_atTop.mpr fun R => ?_
  let A := 4*(|R|+1)/p
  have hA : 0 < A := by unfold A; positivity
  have hR : R ≤ p*A/4 := by
    have hf : p*A/4 = |R|+1 := by unfold A; field_simp
    rw [hf]
    linarith [le_abs_self R]
  have ha := ht.const_mul_atTop hA
  have hsurv := surviving_mass b ha (hc A hA) hp'
  filter_upwards [hsurv,ha.eventually_ge_atTop 100,
    ha.eventually (fits_eventually he), ht.eventually_gt_atTop 0] with j hj hT hfit hpos
  have hu := integer_grid h₂ h₃ hT he hbη hfit (hk j) (hcop j) (hL j)
    (fun d hdk hd => hg j d hdk ((Nat.pow_le_pow_right (by decide) h₀).trans hd))
  have hx : p/2 ≤ gridEntropy μ (L j) / (A*t j - log 8) := by linarith
  have hw : log 8 ≤ A*t j / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have hz := (le_div_iff₀ (by linarith : 0 < A*t j - log 8)).mp hx
  apply (le_div_iff₀ hpos).mpr
  linarith [mul_le_mul_of_nonneg_right hR hpos.le, mul_le_mul_of_nonneg_left hw hp.le]

theorem support_endpoint (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hi : 0 < μ.real irr)
    (hk : ∀ j, 0 < k j) (hcop : ∀ j, (k j).Coprime 6)
    (hL : ∀ j, 4*k j ≤ L j)
    (ht : Tendsto t atTop atTop) (hc : RayConcentration μ k t)
    (hB : 0 < B) (hp : ∀ j, ∀ p ∈ (k j).primeFactors, p ∣ 2^B-1) :
    Tendsto (fun j => gridEntropy μ (L j)/t j) atTop atTop :=
  entropy_endpoint (b₀:=B*2) h₂ h₃ hi hk hcop hL ht hc
    (by norm_num : (0:ℝ)<1/2) (fun j _ hd hb _ hy =>
      common_exponent hB le_rfl (hk j) (hcop j) (hp j) hd hb hy)

end
end SparseReturns
