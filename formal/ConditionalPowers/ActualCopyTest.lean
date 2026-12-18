import ConditionalPowers.ActualCopyCaps
import ConditionalPowers.GaussianTestCombined

/-! The decay exponent in the output Gaussian matches the input
Gaussian test. The actual product of finite copy laws gains the volume
power from its Fourier cutoff and the Gaussian tail from Hoeffding. -/
noncomputable section
namespace ConditionalPowers.ActualCopyTest
open MeasureTheory Set Metric ActualCopyCaps DyadicEnergy NormalizedCopies GaussianTestCombined
open scoped RealInnerProductSpace ENNReal NNReal
variable {V I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [Nonempty K] [DecidableEq J]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem actual_copy_test
    (p : J→I→ℝ) (Z : J→I→V) (hp : ∀ j i,0≤p j i) (hp1 : ∀ j,∑ i,p j i=1)
    (b : OrthonormalBasis K ℝ V) (G : Finset J)
    (hJ : 0<(Fintype.card J:ℝ)) (hG : (Fintype.card J:ℝ)/2≤G.card)
    (R κ D m ε : ℝ) (hR : 0≤R) (hκ : 0<κ) (hD : 0<D) (hm : 0<m)
    (hZ : ∀ j i,‖Z j i‖≤D) (hCopies : 4*R*D≤Real.sqrt (Fintype.card J:ℝ))
    (hCenter : ∀ ξ : V, ∀ j,∑ i,p j i*⟪ξ,Z j i⟫=0)
    (hVar : ∀ ξ : V, ‖ξ‖≤R → ∀ j∈G, κ*‖ξ‖^2 ≤ ∑ i,p j i*(⟪ξ,Z j i⟫)^2)
    (hε : 0<ε) (hεd : ε≤(Module.finrank ℝ V:ℝ)) :
    let d := (Module.finrank ℝ V:ℝ)
    let β := 1/(2*D^2*d)
    let a := (β/4)*ε/d
    let θ := 1-ε/d
    let A := Real.exp (Real.pi^2)*((1/(4*κ))^(d/2)+2^(d/2))
    let B := 3^Module.finrank ℝ V * (1+2*m)^Module.finrank ℝ V*A /
      (1-Real.exp (-a*m^2)*2^Module.finrank ℝ V)
    Real.exp (-a*m^2)*2^Module.finrank ℝ V<1 →
    ∀ (s : ℝ≥0), 0<s → (s:ℝ)^2≤ε/(4*d) →
    Real.exp (-((s:ℝ)^2/2)*R^2)≤(s:ℝ)^Module.finrank ℝ V →
    ∀ y : V,
    let μ := atomic (fun w : J→I=>ENNReal.ofReal (∏ j,p j (w j))) (normalizedPosition Z)
    (∫⁻ x,ENNReal.ofReal (Real.exp (-a*dist y x^2/(s:ℝ)^2)) ∂μ) ≤
      ENNReal.ofReal ((B^θ*(1+2*d)^(1-θ))*(s:ℝ)^(d-ε)*Real.exp (-a*‖y‖^2)) := by
  dsimp only
  let d := (Module.finrank ℝ V:ℝ)
  have hd : 0<d := hε.trans_le hεd
  let β := 1/(2*D^2*d)
  let a := (β/4)*ε/d
  let A := Real.exp (Real.pi^2)*((1/(4*κ))^(d/2)+2^(d/2))
  have hβ : 0<β := by dsimp only [β]; positivity
  have ha : 0<a := by dsimp only [a]; positivity
  intro hGeo s hs hs' hFreq y
  have hs₀ : 0<(s:ℝ) := by exact_mod_cast hs
  have hβ' : β≤a/(s:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hs₀)).mpr
    refine (mul_le_mul_of_nonneg_left hs' hβ.le).trans_eq ?_
    unfold a
    ring
  let μ := atomic (fun w : J→I=>ENNReal.ofReal (∏ j,p j (w j))) (normalizedPosition Z)
  obtain ⟨hμ,hSmall,hTail⟩ := actual_normalized_copy_caps p Z hp hp1 b G hJ hG R κ D hR hκ hD hZ
    hCenter (phase_cutoff_from_copy_count Z hD.le hJ hCopies hZ) hVar hs₀ hFreq
  exact gaussian_test_combined μ hμ y hs ha hm hβ' (A:=A) (C:=2*d) (by dsimp only [A]; positivity)
    (by positivity) hε.le hεd hd hGeo hSmall (hTail y)

omit [FiniteDimensional ℝ V] in
/-- With no good-copy assumption one still obtains the same Gaussian
potential, but without the volume gain. -/
theorem actual_copy_test_no_gain
    (p : J→I→ℝ) (Z : J→I→V) (hp : ∀ j i,0≤p j i) (hp1 : ∀ j,∑ i,p j i=1)
    (b : OrthonormalBasis K ℝ V) (hJ : 0<(Fintype.card J:ℝ))
    (D : ℝ) (hD : 0<D) (hZ : ∀ j i,‖Z j i‖≤D)
    (hCenter : ∀ ξ : V, ∀ j,∑ i,p j i*⟪ξ,Z j i⟫=0)
    (s a : ℝ) (ha : 0≤a) (y : V) :
    let d := (Module.finrank ℝ V:ℝ)
    let β := 1/(2*D^2*d)
    let μ := atomic (fun w : J→I=>ENNReal.ofReal (∏ j,p j (w j))) (normalizedPosition Z)
    β≤a/s^2 → a≤β/4 →
    (∫⁻ x,ENNReal.ofReal (Real.exp (-a*dist y x^2/s^2)) ∂μ) ≤
      ENNReal.ofReal ((1+2*d)*Real.exp (-a*‖y‖^2)) := by
  dsimp only
  intro hScale hRate
  let d := (Module.finrank ℝ V:ℝ)
  let β := 1/(2*D^2*d)
  have hd : 0≤d := by dsimp only [d]; positivity
  obtain ⟨hμ,hTail⟩ := actual_normalized_copy_tail p Z hp hp1 b hJ D hD hZ hCenter
  have H := GaussianTestTail.gaussian_test_tail _ hμ y ha hScale (ENNReal.ofReal (2*d)) (hTail y)
  refine H.trans ?_
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change -β*‖y‖^2/4≤ -a*‖y‖^2
  nlinarith only [mul_le_mul_of_nonneg_right hRate (sq_nonneg (‖y‖))]

end ConditionalPowers.ActualCopyTest
