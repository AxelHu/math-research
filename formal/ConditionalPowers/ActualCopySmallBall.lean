import ConditionalPowers.WeightedCopyTail
import ConditionalPowers.NormalizedCopies

/-! Conditional small balls of the actual independent normalized
copies. The Fourier estimate is used only within the admitted disk;
the remainder is a single explicit positive Gaussian tail. -/
noncomputable section
namespace ConditionalPowers.ActualCopySmallBall
open MeasureTheory Metric GaussianPairs GaussianMajorant NormalizedCopies WeightedCopyTail CopySmallBall
open scoped RealInnerProductSpace ENNReal
variable {V I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem gaussian_strength_ratio {b a : ℝ} (hb : 0<b) (ha : 0<a) (d : ℕ) :
    strength a d/strength b d = (b/a)^((d:ℝ)/2) := by
  unfold strength
  rw [← Real.div_rpow (by positivity : 0≤Real.pi/a) (by positivity : 0≤Real.pi/b)]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem normalized_copies_ball
    (p : J→I→ℝ) (Z : J→I→V) (hp : ∀ j i,0≤p j i) (h1 : ∀ j,∑ i,p j i=1)
    (G : Finset J) (hJ : 0<(Fintype.card J:ℝ)) (hG : (Fintype.card J:ℝ)/2≤G.card)
    (R κ : ℝ) (hR : 0≤R) (hκ : 0<κ)
    (hm : ∀ ξ : V,‖ξ‖≤R → ∀ j,∑ i,p j i*⟪ξ,Z j i⟫=0)
    (hd : ∀ ξ : V,‖ξ‖≤R → ∀ j i a,
        |(-2*Real.pi/(Real.sqrt (Fintype.card J:ℝ)))*(⟪ξ,Z j i⟫-⟪ξ,Z j a⟫)|≤Real.pi)
    (hVar : ∀ ξ : V,‖ξ‖≤R → ∀ j∈G,κ*‖ξ‖^2≤∑ i,p j i*(⟪ξ,Z j i⟫)^2)
    (s : ℝ) (hs : 0<s) (y : V) :
    (∑ w : J→I with dist (normalizedPosition Z w) y≤s, ∏ j,p j (w j)) ≤
      Real.exp (Real.pi^2)*((1/(4*κ))^((Module.finrank ℝ V:ℝ)/2)*s^Module.finrank ℝ V+
        Real.exp (-(s^2/2)*R^2)*2^((Module.finrank ℝ V:ℝ)/2)) := by
  classical
  let q (w : J→I) := ∏ j,p j (w j)
  let pos := normalizedPosition Z
  let φ (ξ : V) := ∑ w,(q w:ℂ)*wave ξ (pos w)
  have hq (w : J→I) : 0≤q w := Finset.prod_nonneg fun j _=>hp j (w j)
  have hq1 : (∑ w,q w)=1 := by
    unfold q
    rw [← Fintype.prod_sum]
    simp only [h1,Finset.prod_const_one]
  have hφ (ξ : V) : ‖φ ξ‖≤1 := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hq _),wave_norm,mul_one,hq1]
  have hMeas : Measurable (fun ξ=>‖φ ξ‖) := by
    apply Measurable.norm
    apply Finset.measurable_sum
    intro w _
    exact measurable_const.mul (FourierSampling.continuous_wave (pos w)).measurable
  have hNear (ξ : V) (hξ : ‖ξ‖≤R) : ‖φ ξ‖≤weight (4*κ) ξ := by
    have H := actual_copies_gaussian p Z hp h1 ξ (hm ξ hξ) (hd ξ hξ) G hJ hG
      (κ*‖ξ‖^2) (by positivity) (hVar ξ hξ)
    have H' : ‖φ ξ‖^2 ≤ Real.exp (-8*(κ*‖ξ‖^2)) := by
      simpa only [φ,q,Complex.ofReal_prod,pos] using H
    have he : (weight (4*κ) ξ)^2=Real.exp (-8*(κ*‖ξ‖^2)) := by
      rw [weight,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [← he] at H'
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_nonneg _) (by norm_num : (2:ℕ)≠0)).mp H'
  have H := weighted_frequency_tail (fun ξ=>‖φ ξ‖) hMeas (fun _=>norm_nonneg _) hφ
    (a:=4*κ) (b:=s^2) (by positivity) (by positivity) hR hNear
  have B := gaussian_ball_bound q hq pos y (b:=s^2) (r:=s) (by positivity)
  have hDen : 0<strength (s^2) (Module.finrank ℝ V) := by unfold strength; positivity
  have heQ : Real.pi^2*s^2/s^2=Real.pi^2 := by field_simp
  rw [heQ] at B
  refine B.trans (mul_le_mul_of_nonneg_left H (by positivity)) |>.trans_eq ?_
  have hR₁ := gaussian_strength_ratio (b:=s^2) (a:=4*κ) (by positivity) (by positivity) (Module.finrank ℝ V)
  have hR₂ := gaussian_strength_ratio (b:=s^2) (a:=s^2/2) (by positivity) (by positivity) (Module.finrank ℝ V)
  have hRs : (s^2/(s^2/2))=2 := by field_simp
  rw [hRs] at hR₂
  calc
    _ = Real.exp (Real.pi^2)*(strength (4*κ) (Module.finrank ℝ V)/strength (s^2) (Module.finrank ℝ V)+
          Real.exp (-(s^2/2)*R^2)*(strength (s^2/2) (Module.finrank ℝ V)/strength (s^2) (Module.finrank ℝ V))) := by
        ring
    _ = _ := by
      have hsPow : (s^2)^((Module.finrank ℝ V:ℝ)/2)=s^Module.finrank ℝ V := by
        rw [← Real.rpow_natCast s 2,← Real.rpow_mul hs.le]
        have he : (↑(2:ℕ):ℝ)*(↑(Module.finrank ℝ V)/2)=Module.finrank ℝ V := by push_cast; ring
        rw [he,Real.rpow_natCast]
      rw [hR₁,hR₂,Real.div_rpow (by positivity : 0≤s^2) (by positivity : 0≤4*κ),hsPow,
        one_div,Real.inv_rpow (by positivity : 0≤4*κ)]
      ring

end ConditionalPowers.ActualCopySmallBall
