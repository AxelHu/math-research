import PeakFlat.ActualMultifrequencyRenewal
import PeakFlat.GaugedFiniteTransfer

/-! The true Fourier value of a finite subset of frequencies is a
limit of genuine gauged finite transfers. At late times every
residual frequency is small, including deterministic transit states. -/
noncomputable section
namespace PeakFlat.ActualFourierTransferLimit
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.LabeledPhaseTransfer PeakFlat.GaugedFiniteTransfer
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

private theorem neg_clock_tendsto (j : ℤ) : Tendsto (fun n : ℕ=>j-(n:ℤ)) atTop atBot := by
  apply tendsto_atBot.mpr
  intro m
  exact (eventually_ge_atTop (j-m).toNat).mono (fun n hn=>by omega)

omit [Fintype K] in
private theorem z_at_negative_clock (ν : Measure V) [IsProbabilityMeasure ν] (J : Finset ℤ)
    (ω : ℤ→K→V) (hω : ∀ k,Tendsto (ω · k) atBot (𝓝 0)) (c : ℤ) (k : K) :
    Tendsto (fun t : ℕ=>z ν J ω (c-(t:ℤ)) k) atTop (𝓝 1) := by
  have H (j : ℤ) : Tendsto (fun t : ℕ=>ω (j+(c-(t:ℤ))) k) atTop (𝓝 0) := by
    simpa only [add_sub_assoc] using (hω k).comp (neg_clock_tendsto (j+c))
  have h := tendsto_finset_sum J (fun j _=>H j)
  have hSum : Tendsto (fun t : ℕ=>∑ j∈J,ω (j+(c-(t:ℤ))) k) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using h
  have Hf := ((fourier_continuous ν).tendsto 0).comp hSum
  have hz : PeakFlat.ActualFourierLaw.fourier ν (0:V)=1 := by
    simp [PeakFlat.ActualFourierLaw.fourier,charFun_zero]
  rw [hz] at Hf
  exact Hf

omit [Fintype I] [Fintype K] in
theorem timed_fourier_tends_one (ν : Measure V) [IsProbabilityMeasure ν] (J : Finset ℤ)
    (d : I→ℕ) (R : I→Equiv.Perm K) (ω : ℤ→K→V)
    (hω : ∀ k,Tendsto (ω · k) atBot (𝓝 0)) :
    Tendsto (timedFourier ν J d R ω) atTop (𝓝 (fun _=>1)) := by
  apply tendsto_pi_nhds.mpr
  intro s
  cases s with
  | inl k =>
      simpa only [timedFourier,timed,zero_sub] using z_at_negative_clock ν J ω hω 0 k
  | inr t =>
      obtain ⟨i,k,r⟩ := t
      have H := z_at_negative_clock ν J ω hω (-(r.val+1:ℕ):ℤ) (R i k)
      have e (n : ℕ) : -(n:ℤ)-(r.val+1:ℕ)= (-(r.val+1:ℕ):ℤ)-(n:ℤ) := by ring
      simpa only [timedFourier,timed,e] using H

theorem true_gauged_fourier_transfer_limit (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0)) (J : Finset ℤ) (v : ℕ→State K d→ℂ)
    (hV : ∀ n s,‖v n s‖=1) (hTail : ∀ᶠ n in atTop,∀ s,v n s=1) :
    Tendsto (fun N=>products (fun n=>step (prob d p) (next d R)
      (gauge (next d R) (label d J ω b) v n) (labeled_nonnegative d p hp) (labeled_row d p hm)
      zero_le_one
      (gauge_unit_coefficient (next d R) (label d J ω b) v (fun n s e=>(label_unit d J ω b n s e).le) hV n))
      0 N (fun _=>1)) atTop (𝓝 (fun s=>timedFourier ν J d R ω 0 s/v 0 s)) :=
  gauged_transfer_phase_limit (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
    (label d J ω b) (timedFourier ν J d R ω) v (fun n s e=>(label_unit d J ω b n s e).le) hV
    (timed_multifrequency_recurrence p A b ν hp hν d R hd ω hω J)
    (timed_fourier_tends_one ν J d R ω hDecay) hTail 0

#print axioms true_gauged_fourier_transfer_limit
end PeakFlat.ActualFourierTransferLimit
