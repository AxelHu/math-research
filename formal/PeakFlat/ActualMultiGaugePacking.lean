import PeakFlat.MultifrequencyGaugeProduct
import PeakFlat.MultipeakTransferBound

/-! Actual Fourier subset sums are limits of the transfers with
the product of the genuine individual peak phases. -/
noncomputable section
namespace PeakFlat.ActualMultiGaugePacking
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.LabeledPhaseTransfer PeakFlat.GaugedFiniteTransfer
  PeakFlat.ActualFourierTransferLimit PeakFlat.MultifrequencyGaugeProduct PeakFlat.MultipeakTransferBound
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

theorem actual_product_phase_fourier_limit (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0)) (J : Finset ℤ)
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) :
    let θ (n : ℕ) (j : ℤ) := gauge (next d R) (label d {j} ω b) (single d R u j) n
    let hStep (n : ℕ) (s : State K d) (e : I⊕Unit) :
        ‖∏ j∈J,θ n j s e‖≤1 :=
      product_phase_norm_le_one J _ (fun j=>
        gauge_unit_coefficient (next d R) (label d {j} ω b) (single d R u j)
          (fun n s e=>(label_unit d {j} ω b n s e).le) (single_norm d R u hu j) n s e)
    let B (n : ℕ) := step (prob d p) (next d R) (fun s e=>∏ j∈J,θ n j s e)
      (labeled_nonnegative d p hp) (labeled_row d p hm) zero_le_one (hStep n)
    Tendsto (fun N=>‖products B 0 N (fun _=>1) (Sum.inl k)‖)
      atTop (𝓝 ‖fourier ν (∑ j∈J,ω j k)‖) := by
  intro θ hStep B
  have H := true_gauged_fourier_transfer_limit p A b ν hp hm hν d R hd ω hω hDecay J
    (many d R u J) (many_norm d R u hu J) (many_eventually_one d R u J)
  have hOp (n : ℕ) : step (prob d p) (next d R) (gauge (next d R) (label d J ω b) (many d R u J) n)
    (labeled_nonnegative d p hp) (labeled_row d p hm) zero_le_one
    (gauge_unit_coefficient (next d R) (label d J ω b) (many d R u J)
      (fun t s e=>(label_unit d J ω b t s e).le) (many_norm d R u hu J) n)=B n := by
    ext w s
    change (∑ e,(prob d p s e:ℂ)*gauge (next d R) (label d J ω b) (many d R u J) n s e*w (next d R s e)) =
      ∑ e,(prob d p s e:ℂ)*(∏ j∈J,θ n j s e)*w (next d R s e)
    simp only [θ,gauged_multipeak_eq d R u J ω b]
  simp only [hOp] at H
  have H' := ((continuous_apply (Sum.inl k)).continuousAt.tendsto.comp H).norm
  simpa only [Function.comp_apply,timedFourier,timed,Nat.cast_zero,neg_zero,z,add_zero,
    norm_div,many_norm d R u hu J,div_one] using H'

#print axioms actual_product_phase_fourier_limit
end PeakFlat.ActualMultiGaugePacking
