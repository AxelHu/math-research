import ObservedBands.Visible.PacketIntegral
import ObservedBands.Visible.Approximation

/-! A pointwise estimate for the Fourier transform with a bounded
Lipschitz amplitude. It applies to every compactly supported probability,
with no regularity assumption on the probability itself. -/

noncomputable section
namespace Visible
open MeasureTheory Real Finset Set PeakFlat.LowPassSchwartz PeakFlat.ActualFourierLaw

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι] [DecidableEq ι] {N : ℕ} {τ Q L B : ℝ} {K : Set V}
  [MeasurableSpace V] [BorelSpace V]

def transform (ν : Measure V) (f : V → ℂ) (ξ : V) :=
  ∫ x, f x * phase ξ x ∂ν

structure Amplitude (K : Set V) (f : V → ℂ) (L : ℝ) : Prop where
  nonnegative : 0≤L
  bounded : ∀ x∈K, ‖f x‖≤L
  regular : ∀ x∈K, ∀ y∈K, ‖f x-f y‖≤L*‖x-y‖

variable (ν : Measure V) [IsProbabilityMeasure ν]

theorem packet_approx (b : OrthonormalBasis ι ℝ V) (hN : 0<N)
    {f : V → ℂ} (hf : Amplitude K f L) {y : (ι → Fin N) → V} (hy : ∀ k, y k∈K)
    {ξ : V} (hs : ∀ i j : ι → Fin N, ‖fourier ν (ξ+vector b τ i-vector b τ j)‖≤B) :
    Integrable (fun x => approx b τ y f x * phase ξ x) ν ∧
    ‖transform ν (approx b τ y f) ξ‖≤ (N:ℝ)^Fintype.card ι * (L*B) := by
  let H (k : ι → Fin N) (x : V) := f (y k) *
    ((squareSum (vector b τ) (scalar k) x : ℂ) * phase ξ x)
  have he (x : V) : approx b τ y f x * phase ξ x = ∑ k, H k x := by
    rw [approx,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [packet,mul_assoc]
    rfl
  have hi (k : ι → Fin N) : Integrable (H k) ν :=
    ((packet_integral ν (vector b τ) (scalar k) ξ).1).const_mul _
  have hb (k : ι → Fin N) : ‖∫ x, H k x ∂ν‖ ≤ L*B := by
    have hp := packet_estimate ν (vector b τ) (scalar k) ξ (scalar_norm hN k) hs
    unfold H
    erw [integral_const_mul (f (y k)) (fun x =>
      (squareSum (vector b τ) (scalar k) x:ℂ)*phase ξ x)]
    rw [norm_mul]
    exact mul_le_mul (hf.bounded _ (hy k)) hp (norm_nonneg _) hf.nonnegative
  unfold transform
  simp_rw [he]
  refine ⟨integrable_finset_sum _ fun k _ => hi k,?_⟩
  rw [integral_finset_sum _ fun k _ => hi k]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hb k).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

theorem integrable_amplitude {f : V → ℂ} (hf : Amplitude K f L)
    (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (ξ : V) :
    Integrable (fun x => f x*phase ξ x) ν := by
  have hl : LipschitzOnWith ⟨L,hf.nonnegative⟩ f K := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact hf.regular _ hx _ hy
  have hp : Continuous (phase ξ) := by unfold phase; fun_prop
  have hi : IntegrableOn (fun x => f x*phase ξ x) K ν :=
    ContinuousOn.integrableOn_compact hc (hl.continuousOn.mul hp.continuousOn)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ha] at hi

theorem weighted_estimate (b : OrthonormalBasis ι ℝ V) (hN : 0<N) (ht : 0<τ)
    (hQ : 4*τ*Q≤1) (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (hb : ∀ x∈K, ‖x‖≤Q)
    {f : V → ℂ} (hf : Amplitude K f L)
    {ξ : V} (hs : ∀ i j : ι → Fin N, ‖fourier ν (ξ+vector b τ i-vector b τ j)‖≤B) :
    ‖transform ν f ξ‖ ≤ L*(meshError (Fintype.card ι) N τ + (N:ℝ)^Fintype.card ι * B) := by
  obtain ⟨y,hy,h⟩ := approximation b hN ht hQ hc ha.exists hb
  obtain ⟨hi,hp⟩ := packet_approx ν b hN hf hy hs
  have he : ‖transform ν f ξ-transform ν (approx b τ y f) ξ‖ ≤
      L*meshError (Fintype.card ι) N τ := by
    rw [transform,transform,←integral_sub (integrable_amplitude ν hf hc ha ξ) hi]
    have he' : ∀ᵐ x ∂ν, ‖f x*phase ξ x-approx b τ y f x*phase ξ x‖ ≤
        L*meshError (Fintype.card ι) N τ := by
      filter_upwards [ha] with x hx
      rw [←sub_mul,norm_mul,phase_norm,mul_one]
      exact h f L hf.nonnegative hf.regular x hx
    simpa using norm_integral_le_of_norm_le_const he'
  linarith only [he,hp,norm_sub_norm_le (transform ν f ξ) (transform ν (approx b τ y f) ξ)]

end Visible
