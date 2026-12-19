import PeakFlat.ActualCoreFrequency
import PeakFlat.ActualFrequencyEnvelopes
import PeakFlat.AnnulusVolumeDecay
import Mathlib.Tactic

/-! Uniform central positivity of the actual signed Fourier cutoff for
bounded, centered normalized arrays with uniformly elliptic block energy. -/
noncomputable section
namespace PeakFlat.ActualCentralPositivity
open Module MeasureTheory Measure Set Filter Topology Metric
open LowPassSchwartz ActualFourierLaw ActualArray CenteredTaylor FourierCollision FourierQuadratic
  ArrayGaussianCovariance UniformCentralArray ActualCoreFrequency ActualFrequencyEnvelopes
  AnnulusVolumeDecay SignedFourierTransport ScaledCutoffDerivatives
open scoped RealInnerProductSpace FourierTransform SchwartzMap ENNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Nontrivial V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W] [Nontrivial W]
  [MeasurableSpace W] [BorelSpace W]

theorem actual_central_positivity {P : ℕ→Type*}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (hSpan : Submodule.span ℝ ν.support=⊤)
    (hDiff : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    (hStrict : ∀ z : V,z≠0→‖fourier ν z‖<1)
    {Q Qd D A E K : ℝ} (hQ : 0<Q) (hQd : 0≤Qd) (hD : 0<D) (hA : 0<A)
    (hE : 0<E) (hK : 0<K)
    (hν : ∀ᵐ x ∂ν,‖x‖≤Q) (hdν : ∀ᵐ x ∂differenceLaw ν,‖x‖≤Qd)
    (hCenter : ∀ v : V,(∫ x,phaseArg v x ∂ν)=0)
    (L : ∀ n,P n→Fin (n+1)→V→L[ℝ] W)
    (hL : ∀ n x i,‖(L n x i).adjoint‖≤D/Real.sqrt ((n:ℝ)+1))
    (hEnergy : ∀ n x u,A*‖u‖^2≤∑ i,‖(L n x i).adjoint u‖^2)
    (hUpper : ∀ n x u,∑ i,‖(L n x i).adjoint u‖^2≤E*‖u‖^2)
    (χ : 𝓢(W,ℂ)) (hχ : ∀ u,‖u‖≤1 → χ u=1) (hχ₁ : ∀ u,‖χ u‖≤1)
    (hχ₀ : ∀ u,2≤‖u‖ → χ u=0) (R₀ : ℝ) :
    ∃ c>0,∀ᶠ n : ℕ in atTop,∀ x (y : W),‖y‖≤R₀ →
      c≤(band (dilatedCutoff χ (K*Real.sqrt ((n:ℝ)+1))) (arrayLaw ν (L n x)) y).re := by
  have hMom : MemLp id 2 ν := (memLp_const Q).mono' continuous_id.aestronglyMeasurable hν
  -- The base lower covariance constant is independent of the number of factors.
  obtain ⟨q,hq,hqν⟩ := quadraticMass_uniform ν hSpan hν
  obtain ⟨g,hg,r,hr,hNear⟩ := actual_fourier_gaussian_near_origin ν hDiff hQd hdν
  let a := min (((2*Real.pi)^2/2)*q*A) (g*A)
  have ha : 0<a := lt_min (by positivity) (mul_pos hg hA)
  let B := ((2*Real.pi)^2/2)*Q^2*E
  have hB : 0<B := by positivity
  let b := r/D
  have hb : 0<b := div_pos hr hD
  have hbD : D*b≤r := by
    dsimp [b]
    rw [mul_div_cancel₀ _ hD.ne']
  -- Use the same compact-annulus gap for every finite number of copies.
  have hCovLo (n : ℕ) (x : P n) (u : W) :
      a*‖u‖^2 ≤ inner ℝ (gaussianCovariance ν (L n x) u) u := by
    rw [gaussianCovariance_quadratic ν hMom]
    have hh (z : V) : phaseVariance ν z=(2*Real.pi)^2*quadraticMass ν z := by
      unfold phaseVariance quadraticMass
      have e (w : V) : (phaseArg z w)^2=(2*Real.pi)^2*(inner ℝ w z)^2 := by
        unfold phaseArg
        rw [mul_pow]
      simp_rw [e]
      exact integral_const_mul (μ:=ν) _ (fun w=> (inner ℝ w z)^2)
    have hh' : ∑ i,((2*Real.pi)^2*q)*‖(L n x i).adjoint u‖^2 ≤
        ∑ i,phaseVariance ν ((L n x i).adjoint u) := Finset.sum_le_sum fun i _=>by
      rw [hh,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hqν _) (sq_nonneg _)
    rw [←Finset.mul_sum] at hh'
    have hXX := (mul_le_mul_of_nonneg_left (hEnergy n x u)
      (show 0≤(2*Real.pi)^2*q by positivity)).trans hh'
    calc
      _ ≤ (((2*Real.pi)^2/2)*q*A)*‖u‖^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = ((2*Real.pi)^2*q*(A*‖u‖^2))/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hXX (by norm_num)
  have hCovHi (n : ℕ) (x : P n) (u : W) :
      inner ℝ (gaussianCovariance ν (L n x) u) u ≤ B*‖u‖^2 := by
    rw [gaussianCovariance_quadratic ν hMom]
    have H : ∑ i,phaseVariance ν ((L n x i).adjoint u) ≤
        ∑ i,((2*Real.pi)^2*Q^2)*‖(L n x i).adjoint u‖^2 :=
      Finset.sum_le_sum fun i _=>phaseVariance_upper_bound ν hν ((L n x i).adjoint u)
    rw [←Finset.mul_sum] at H
    calc
      _ ≤ ((2*Real.pi)^2*Q^2*(E*‖u‖^2))/2 := div_le_div_of_nonneg_right
        (H.trans (mul_le_mul_of_nonneg_left (hUpper n x u) (by positivity))) (by norm_num)
      _ = _ := by dsimp [B]; ring
  let S (n : ℕ) := Real.sqrt ((n:ℝ)+1)
  let R (n : ℕ) := 2*K*S n
  let χ' (n : ℕ) := dilatedCutoff χ (K*S n)
  have hχI (n : ℕ) : Integrable (χ' n) :=
    χ.integrable.comp_smul (inv_ne_zero (by dsimp [S]; positivity))
  have hχL (n : ℕ) (u : W) : ‖χ' n u‖≤1 := hχ₁ _
  have hTail (n : ℕ) (x : P n) (u : W) (hu : ‖u‖≤b*S n) :
      ‖χ' n u*fourier (arrayLaw ν (L n x)) u‖≤Real.exp (-a*‖u‖^2) := by
    rw [norm_mul]
    have H := actual_array_gaussian_envelope ν (L n x) hD.le hg.le hbD hNear
      (fun i=>by simpa only [Fintype.card_fin,Nat.cast_succ] using hL n x i) u
      (by simpa only [Fintype.card_fin,Nat.cast_succ,S] using hu) (hEnergy n x u)
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hχL n u)).trans H).trans
      (Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_right (min_le_right (((2*Real.pi)^2/2)*q*A) (g*A)) (sq_nonneg ‖u‖)
        dsimp only [a]
        linarith only [hm]))
  have hOutside (n : ℕ) (u : W) (hu : R n<‖u‖) : χ' n u=0 := by
    apply hχ₀
    have hS : 0<K*S n := by dsimp [S]; positivity
    change 2≤‖((K*S n)⁻¹ : ℝ) • u‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le),←div_eq_inv_mul]
    apply (le_div_iff₀ hS).mpr
    simpa only [R,mul_assoc] using hu.le
  -- A single gap works on the compact annulus of all normalized block frequencies.
  let l := b*Real.sqrt (A/2)
  have hl : 0<l := mul_pos hb (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨p,hp,hGap⟩ := compact_annulus_uniform_gap ν hStrict (b:=2*K*D) hl
  let t := max (1/2:ℝ) p
  have ht : 0<t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht₁ : t<1 := max_lt (by norm_num) hp.2
  let β := A/(2*D^2)
  have hβ : 0<β := by positivity
  let η (n : ℕ) := t^(β*((n:ℝ)+1))
  have hAnn' (n : ℕ) (x : P n) (u : W) (h₀ : b*S n<‖u‖) (h₁ : ‖u‖≤R n) :
      ‖χ' n u*fourier (arrayLaw ν (L n x)) u‖≤η n := by
    have h := actual_normalized_array_annulus_bound ν hD hA hb hp hGap (I:=Fin (n+1))
      (L n x) u (fun i=>by simpa only [Fintype.card_fin,Nat.cast_succ] using hL n x i) (hEnergy n x u)
      (by simpa only [Fintype.card_fin,Nat.cast_succ,S] using h₀.le)
      (by simpa only [Fintype.card_fin,Nat.cast_succ,R,S] using h₁)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχL n u)).trans
      (by simpa only [η,t,β,Fintype.card_fin,Nat.cast_succ] using h)
  have hVol := sqrt_volume_times_rpow_tendsto_zero (V:=W) (K:=2*K) ht ht₁ hβ (by positivity)
  exact actual_array_uniform_central_band ν hMom L χ' hχI ha hB hCovLo hCovHi
    (fun n=>b*S n) R η (fun _=>by positivity)
    (actual_uniform_core_with_dilated_cutoff ν L χ hχ hD.le hQ.le hK hν hL hCenter)
    hTail hAnn' hOutside hVol


theorem actual_central_position_and_bound_for_card_tending {I P : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,Nonempty (I n)]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (hSpan : Submodule.span ℝ ν.support=⊤)
    (hDiff : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    (hStrict : ∀ z : V,z≠0→‖fourier ν z‖<1)
    {Q Qd D A E K : ℝ} (hQ : 0<Q) (hQd : 0≤Qd) (hD : 0<D) (hA : 0<A)
    (hE : 0<E) (hK : 0<K)
    (hν : ∀ᵐ x ∂ν,‖x‖≤Q) (hdν : ∀ᵐ x ∂differenceLaw ν,‖x‖≤Qd)
    (hCenter : ∀ v : V,(∫ x,phaseArg v x ∂ν)=0)
    (L : ∀ n,P n→I n→V→L[ℝ] W)
    (hL : ∀ n x i,‖(L n x i).adjoint‖≤D/Real.sqrt (Fintype.card (I n):ℝ))
    (hEnergy : ∀ n x u,A*‖u‖^2≤∑ i,‖(L n x i).adjoint u‖^2)
    (hUpper : ∀ n x u,∑ i,‖(L n x i).adjoint u‖^2≤E*‖u‖^2)
    (χ : 𝓢(W,ℂ)) (hχ : ∀ u,‖u‖≤1 → χ u=1) (hχ₁ : ∀ u,‖χ u‖≤1)
    (hχ₀ : ∀ u,2≤‖u‖ → χ u=0) (R₀ : ℝ)
    (hnCard : Tendsto (fun n : ℕ=>(Fintype.card (I n):ℝ)) atTop atTop) :
    ∃ c>0,∃ M>0,∀ᶠ n : ℕ in atTop,∀ x (y : W),
      ‖band (dilatedCutoff χ (K*Real.sqrt (Fintype.card (I n):ℝ))) (arrayLaw ν (L n x)) y‖≤M ∧
      (‖y‖≤R₀ → c≤(band (dilatedCutoff χ (K*Real.sqrt (Fintype.card (I n):ℝ))) (arrayLaw ν (L n x)) y).re) := by
  have hMom : MemLp id 2 ν := (memLp_const Q).mono' continuous_id.aestronglyMeasurable hν
  -- The base lower covariance constant is independent of the number of factors.
  obtain ⟨q,hq,hqν⟩ := quadraticMass_uniform ν hSpan hν
  obtain ⟨g,hg,r,hr,hNear⟩ := actual_fourier_gaussian_near_origin ν hDiff hQd hdν
  let a := min (((2*Real.pi)^2/2)*q*A) (g*A)
  have ha : 0<a := lt_min (by positivity) (mul_pos hg hA)
  let B := ((2*Real.pi)^2/2)*Q^2*E
  have hB : 0<B := by positivity
  let b := r/D
  have hb : 0<b := div_pos hr hD
  have hbD : D*b≤r := by
    dsimp [b]
    rw [mul_div_cancel₀ _ hD.ne']
  -- Use the same compact-annulus gap for every finite number of copies.
  have hCovLo (n : ℕ) (x : P n) (u : W) :
      a*‖u‖^2 ≤ inner ℝ (gaussianCovariance ν (L n x) u) u := by
    rw [gaussianCovariance_quadratic ν hMom]
    have hh (z : V) : phaseVariance ν z=(2*Real.pi)^2*quadraticMass ν z := by
      unfold phaseVariance quadraticMass
      have e (w : V) : (phaseArg z w)^2=(2*Real.pi)^2*(inner ℝ w z)^2 := by
        unfold phaseArg
        rw [mul_pow]
      simp_rw [e]
      exact integral_const_mul (μ:=ν) _ (fun w=> (inner ℝ w z)^2)
    have hh' : ∑ i,((2*Real.pi)^2*q)*‖(L n x i).adjoint u‖^2 ≤
        ∑ i,phaseVariance ν ((L n x i).adjoint u) := Finset.sum_le_sum fun i _=>by
      rw [hh,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hqν _) (sq_nonneg _)
    rw [←Finset.mul_sum] at hh'
    have hXX := (mul_le_mul_of_nonneg_left (hEnergy n x u)
      (show 0≤(2*Real.pi)^2*q by positivity)).trans hh'
    calc
      _ ≤ (((2*Real.pi)^2/2)*q*A)*‖u‖^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = ((2*Real.pi)^2*q*(A*‖u‖^2))/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hXX (by norm_num)
  have hCovHi (n : ℕ) (x : P n) (u : W) :
      inner ℝ (gaussianCovariance ν (L n x) u) u ≤ B*‖u‖^2 := by
    rw [gaussianCovariance_quadratic ν hMom]
    have H : ∑ i,phaseVariance ν ((L n x i).adjoint u) ≤
        ∑ i,((2*Real.pi)^2*Q^2)*‖(L n x i).adjoint u‖^2 :=
      Finset.sum_le_sum fun i _=>phaseVariance_upper_bound ν hν ((L n x i).adjoint u)
    rw [←Finset.mul_sum] at H
    calc
      _ ≤ ((2*Real.pi)^2*Q^2*(E*‖u‖^2))/2 := div_le_div_of_nonneg_right
        (H.trans (mul_le_mul_of_nonneg_left (hUpper n x u) (by positivity))) (by norm_num)
      _ = _ := by dsimp [B]; ring
  let S (n : ℕ) := Real.sqrt (Fintype.card (I n):ℝ)
  let R (n : ℕ) := 2*K*S n
  let χ' (n : ℕ) := dilatedCutoff χ (K*S n)
  have hχI (n : ℕ) : Integrable (χ' n) :=
    χ.integrable.comp_smul (inv_ne_zero (by dsimp [S]; positivity))
  have hχL (n : ℕ) (u : W) : ‖χ' n u‖≤1 := hχ₁ _
  have hTail (n : ℕ) (x : P n) (u : W) (hu : ‖u‖≤b*S n) :
      ‖χ' n u*fourier (arrayLaw ν (L n x)) u‖≤Real.exp (-a*‖u‖^2) := by
    rw [norm_mul]
    have H := actual_array_gaussian_envelope ν (L n x) hD.le hg.le hbD hNear
      (hL n x) u
      (by simpa only [S] using hu) (hEnergy n x u)
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hχL n u)).trans H).trans
      (Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_right (min_le_right (((2*Real.pi)^2/2)*q*A) (g*A)) (sq_nonneg ‖u‖)
        dsimp only [a]
        linarith only [hm]))
  have hOutside (n : ℕ) (u : W) (hu : R n<‖u‖) : χ' n u=0 := by
    apply hχ₀
    have hS : 0<K*S n := by dsimp [S]; positivity
    change 2≤‖((K*S n)⁻¹ : ℝ) • u‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le),←div_eq_inv_mul]
    apply (le_div_iff₀ hS).mpr
    simpa only [R,mul_assoc] using hu.le
  -- A single gap works on the compact annulus of all normalized block frequencies.
  let l := b*Real.sqrt (A/2)
  have hl : 0<l := mul_pos hb (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨p,hp,hGap⟩ := compact_annulus_uniform_gap ν hStrict (b:=2*K*D) hl
  let t := max (1/2:ℝ) p
  have ht : 0<t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht₁ : t<1 := max_lt (by norm_num) hp.2
  let β := A/(2*D^2)
  have hβ : 0<β := by positivity
  let η (n : ℕ) := t^(β*(Fintype.card (I n):ℝ))
  have hAnn' (n : ℕ) (x : P n) (u : W) (h₀ : b*S n<‖u‖) (h₁ : ‖u‖≤R n) :
      ‖χ' n u*fourier (arrayLaw ν (L n x)) u‖≤η n := by
    have h := actual_normalized_array_annulus_bound ν hD hA hb hp hGap (I:=I n)
      (L n x) u (hL n x) (hEnergy n x u)
      (by simpa only [S] using h₀.le)
      (by simpa only [R,S] using h₁)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχL n u)).trans
      (by simpa only [η,t,β] using h)
  have hVol := (sqrt_volume_times_rpow_real_tendsto_zero (V:=W) (K:=2*K) ht ht₁ hβ (by positivity)).comp hnCard
  exact actual_array_uniform_central_band_and_bound ν hMom L χ' hχI ha hB hCovLo hCovHi
    (fun n=>b*S n) R η (fun _=>by positivity)
    (actual_uniform_core_for_card_tending ν L χ hχ hD.le hQ.le hK hν hL hCenter hnCard)
    hTail hAnn' hOutside hVol

#print axioms actual_central_positivity
end PeakFlat.ActualCentralPositivity
