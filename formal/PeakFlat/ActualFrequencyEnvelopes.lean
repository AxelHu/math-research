import PeakFlat.ManyFrequencyBlocks
import PeakFlat.ActualArray
import Mathlib.Tactic

/-! The actual normalized independent array has a Gaussian central
frequency envelope and exponential suppression on every prescribed
compact-normalized outer annulus. -/
noncomputable section
namespace PeakFlat.ActualFrequencyEnvelopes
open MeasureTheory Measure Set Metric Module
open ActualFourierLaw ActualArray ManyFrequencyBlocks
open scoped RealInnerProductSpace ENNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {I : Type*} [Fintype I] [Nonempty I]

theorem actual_array_gaussian_envelope (ν : Measure V) [IsProbabilityMeasure ν]
    (L : I→V→L[ℝ] W) {D A c r b : ℝ} (hD : 0≤D) (hc : 0≤c)
    (hb : D*b≤r)
    (hGaussian : ∀ v : V,‖v‖≤r→‖fourier ν v‖≤Real.exp (-c*‖v‖^2))
    (hL : ∀ i,‖(L i).adjoint‖≤D/Real.sqrt (Fintype.card I))
    (u : W) (hu : ‖u‖≤b*Real.sqrt (Fintype.card I))
    (hEnergy : A*‖u‖^2≤∑ i,‖(L i).adjoint u‖^2) :
    ‖fourier (arrayLaw ν L) u‖≤Real.exp (-c*A*‖u‖^2) := by
  let S := Real.sqrt (Fintype.card I)
  have hS : 0<S := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hNear (i : I) : ‖(L i).adjoint u‖≤r := by
    have h := mul_le_mul (hL i) hu (norm_nonneg _) (div_nonneg hD hS.le)
    calc
      _ ≤ ‖(L i).adjoint‖*‖u‖ := (L i).adjoint.le_opNorm _
      _ ≤ D/S*(b*S) := h
      _ = D*b := by field_simp
      _ ≤ r := hb
  exact arrayLaw_local_gaussian ν L u hc hGaussian hNear hEnergy

theorem actual_normalized_array_annulus_bound (ν : Measure V) [IsProbabilityMeasure ν]
    {D A b K p : ℝ} (hD : 0<D) (hA : 0<A) (hb : 0<b)
    (hp : p∈Ico 0 1)
    (hGap : ∀ v : V,b*Real.sqrt (A/2)≤‖v‖ → ‖v‖≤2*K*D → ‖fourier ν v‖≤p)
    (L : I→V→L[ℝ] W) (u : W)
    (hL : ∀ i,‖(L i).adjoint‖≤D/Real.sqrt (Fintype.card I))
    (hEnergy : A*‖u‖^2≤∑ i,‖(L i).adjoint u‖^2)
    (hLower : b*Real.sqrt (Fintype.card I)≤‖u‖)
    (hUpper : ‖u‖≤2*K*Real.sqrt (Fintype.card I)) :
    ‖fourier (arrayLaw ν L) u‖≤(max (1/2:ℝ) p)^(A/(2*D^2)*Fintype.card I) := by
  let h := b*Real.sqrt (A/2)
  have hh : 0<h := mul_pos hb (Real.sqrt_pos.mpr (by positivity))
  let q := max (1/2:ℝ) p
  have hq : 0<q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq₁ : q<1 := max_lt (by norm_num) hp.2
  let N : ℝ := Fintype.card I
  let S := Real.sqrt N
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have hS : 0<S := Real.sqrt_pos.mpr hN
  have hSS : S^2=N := Real.sq_sqrt hN.le
  have hu : u≠0 := norm_pos_iff.mp ((mul_pos hb hS).trans_le hLower)
  have hNorm (i : I) : ‖(L i).adjoint u‖≤(D/S)*‖u‖ :=
    ((L i).adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
  have hCap (i : I) : N*‖(L i).adjoint u‖^2≤D^2*‖u‖^2 := by
    have H := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2) hN.le
    refine H.trans_eq ?_
    rw [mul_pow,div_pow,hSS]
    field_simp
  have hScale : N*h^2≤(A/2)*‖u‖^2 := by
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLower 2)
      (by positivity : 0≤A/2)
    refine le_trans ?_ H
    dsimp only [h]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤A/2),hSS]
    ring_nf; rfl
  have hFar (v : V) (hv : h≤‖v‖) (hv' : ‖v‖≤2*K*D) : ‖fourier ν v‖≤q :=
    (hGap v hv hv').trans (le_max_right _ _)
  -- The counting proof is applied to truncating the high-frequency test
  -- outside the admissible compact annulus. Our actual blocks never reach it.
  have hCap' (i : I) : ‖(L i).adjoint u‖≤2*K*D := by
    refine (hNorm i).trans ?_
    calc
      _ ≤ D/S*(2*K*S) := mul_le_mul_of_nonneg_left hUpper (div_nonneg hD.le hS.le)
      _ = _ := by field_simp
  -- Select the same set using the quantitative block-energy estimate.
  have hX : 0<‖u‖^2 := pow_pos (norm_pos_iff.mpr hu) _
  let f (i : I) := N*‖(L i).adjoint u‖^2/‖u‖^2
  have hF (i : I) : f i≤D^2 := (div_le_iff₀ hX).mpr (hCap i)
  have hSum : A*N≤∑ i,f i := by
    simp only [f,←Finset.sum_div,←Finset.mul_sum]
    apply (le_div_iff₀ hX).mpr
    exact (show A*N*‖u‖^2=N*(A*‖u‖^2) by ring).le.trans
      (mul_le_mul_of_nonneg_left hEnergy hN.le)
  obtain ⟨G,hCard,hGood⟩ := many_large_entries_of_energy f hA (sq_pos_of_pos hD) hF hSum
  have H (i : I) (hi : i∈G) : ‖fourier ν ((L i).adjoint u)‖≤q := by
    refine hFar _ ?_ (hCap' i)
    have e : h^2≤‖(L i).adjoint u‖^2 :=
      le_of_mul_le_mul_left (hScale.trans ((le_div_iff₀ hX).mp (hGood i hi))) hN
    exact (sq_le_sq₀ hh.le (norm_nonneg _)).mp e
  exact (arrayLaw_decay_on_many_blocks ν L u G H).trans
    (by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hq hq₁.le hCard)

#print axioms actual_array_gaussian_envelope
#print axioms actual_normalized_array_annulus_bound
end PeakFlat.ActualFrequencyEnvelopes
