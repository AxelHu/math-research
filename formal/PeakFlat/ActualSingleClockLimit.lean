import PeakFlat.ActualLocalPhaseClock
import PeakFlat.CentralTransferSandwich

/-! The complex (not just absolute) localized one-peak probe limit. -/
noncomputable section
namespace PeakFlat.ActualSingleClockLimit
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal PeakFlat.TransitMarkovKernel
  PeakFlat.GaugedFiniteTransfer PeakFlat.MultifrequencyGaugeProduct PeakFlat.ActualLocalPhaseClock
  PeakFlat.LabeledWindowRank PeakFlat.LabeledPhaseTransfer PeakFlat.CentralTransferSandwich
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

theorem actual_single_clock_complex_limit (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (m : ℕ) :
    let B := onePeak (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
      (localPhase d R u ω b) (fun j s e=>(local_phase_norm d R u ω b hu j s e).le)
    Tendsto (fun N=>products (raw B m) 0 N (fun _=>1)) atTop
      (𝓝 (fun s=>timedFourier ν {(m:ℤ)} d R ω 0 s/single d R u m 0 s)) := by
  intro B
  have hTail : ∀ᶠ n : ℕ in atTop,∀ s,single d R u (m:ℤ) n s=1 := by
    exact (eventually_ge_atTop m).mono (fun n hn s=>single_one_of_early d R u _ _ _ (by omega))
  have hlim := PeakFlat.ActualFourierTransferLimit.true_gauged_fourier_transfer_limit p A b ν hp hm hν
    d R hd ω hω hDecay {(m:ℤ)} (single d R u m) (single_norm d R u hu m) hTail
  let A' n := PeakFlat.LabeledPhaseTransfer.step (prob d p) (next d R)
    (gauge (next d R) (label d {(m:ℤ)} ω b) (single d R u m) n)
    (labeled_nonnegative d p hp) (labeled_row d p hm) zero_le_one
    (gauge_unit_coefficient _ _ _ (fun n s e=>(label_unit d {(m:ℤ)} ω b n s e).le)
      (single_norm d R u hu m) n)
  have hEq : A'=raw B m := by
    funext n
    ext v s
    change (∑ e,(prob d p s e:ℂ)*
        gauge (next d R) (label d {(m:ℤ)} ω b) (single d R u m) n s e*v (next d R s e)) =
      ∑ e,(prob d p s e:ℂ)*localPhase d R u ω b ((m:ℤ)-n) s e*v (next d R s e)
    refine sum_congr rfl fun e _=>?_
    by_cases h : prob d p s e=0
    · simp only [h,Complex.ofReal_zero,zero_mul]
    · rw [local_phase_match p d R hd u hu ω b m n s e h]
  change Tendsto (fun N=>products A' 0 N (fun _=>1)) atTop _ at hlim
  simpa only [hEq] using hlim

#print axioms actual_single_clock_complex_limit
end PeakFlat.ActualSingleClockLimit
