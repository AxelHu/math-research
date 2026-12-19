import PeakFlat.ActualLocalPhaseClock
import PeakFlat.RieszOrthogonality

/-! True signed Fourier modes retain their complex values after
gauging. This is the identity needed for both signs of the Riesz
test, rather than the absolute-value packing statement. -/
noncomputable section
namespace PeakFlat.SignedLocalClock
open MeasureTheory Filter Topology Finset
open PeakFlat.LowPassSchwartz PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.GaugedFiniteTransfer PeakFlat.MultifrequencyGaugeProduct
  PeakFlat.LabeledPhaseTransfer PeakFlat.PaddedPhaseGauge PeakFlat.ActualLocalPhaseClock PeakFlat.RieszOrthogonality
open scoped NNReal ENNReal ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

def signedValue (a : Fin 3) (z : ℂ) : ℂ :=
  if a=0 then 1 else if a=1 then z else conj z

def signedVector {V : Type*} [AddGroup V] (a : Fin 3) (z : V) : V :=
  if a=0 then 0 else if a=1 then z else -z

theorem signedValue_one (a : Fin 3) : signedValue a 1=1 := by fin_cases a <;> simp [signedValue]
theorem signedValue_mul (a : Fin 3) (x y : ℂ) :
    signedValue a (x*y)=signedValue a x*signedValue a y := by fin_cases a <;> simp [signedValue]
theorem signedValue_div (a : Fin 3) (x y : ℂ) :
    signedValue a (x/y)=signedValue a x/signedValue a y := by fin_cases a <;> simp [signedValue,map_div₀]
theorem signedValue_norm (a : Fin 3) {z : ℂ} (hz : ‖z‖=1) : ‖signedValue a z‖=1 := by
  fin_cases a <;> simp [signedValue,hz]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_signed (a : Fin 3) (v x : V) :
    phase (signedVector a v) x=signedValue a (phase v x) := by
  fin_cases a <;> simp [signedVector,signedValue,phase_zero,phase_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem map_signed (A : V→L[ℝ] V) (a : Fin 3) (v : V) :
    A (signedVector a v)=signedVector a (A v) := by
  fin_cases a <;> simp [signedVector]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem signed_tendsto_zero (a : Fin 3) {f : ℤ→V} (h : Tendsto f atBot (𝓝 0)) :
    Tendsto (fun n=>signedVector a (f n)) atBot (𝓝 0) := by
  fin_cases a
  · simp [signedVector]
  · simpa [signedVector] using h
  · simpa [signedVector] using h.neg

theorem true_signed_local_phase_limit {m : ℕ} (c : Fin m→ℤ) (σ : Fin m→Fin 3)
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) :
    let L (n : ℕ) (s : State K d) (e : I⊕Unit) :=
      ∏ j,signedValue (σ j) (localPhase d R u ω b (c j-n) s e)
    let B (n : ℕ) := step (prob d p) (next d R) (L n)
      (labeled_nonnegative d p hp) (labeled_row d p hm) zero_le_one
      (fun s e=>by
        simp only [L,norm_prod,signedValue_norm _ (local_phase_norm d R u ω b hu _ _ _),prod_const_one,le_refl])
    Tendsto (fun N=>products B 0 N (fun _=>1) (Sum.inl k)) atTop
      (𝓝 (fourier ν (∑ j,signedVector (σ j) (ω (c j) k)) /
        (∏ j,signedValue (σ j) (padGauge u (c j) k)))) := by
  intro L B
  let Ω (n : ℤ) (k : K) := ∑ j,signedVector (σ j) (ω (c j+n) k)
  let v (n : ℕ) (s : State K d) := ∏ j,signedValue (σ j) (single d R u (c j) n s)
  have hΩ (x : ℤ) (y : K) (i : I) : (A i).adjoint (Ω x y)=Ω (x-d i) (R i y) := by
    simp only [Ω,map_sum,map_signed,hω,←add_sub_assoc]
  have hΩD (y : K) : Tendsto (Ω · y) atBot (𝓝 0) := by
    have H (j : Fin m) : Tendsto (fun n : ℤ=>ω (c j+n) y) atBot (𝓝 0) := by
      apply (hDecay y).comp
      exact tendsto_atBot.mpr (fun a=>(eventually_le_atBot (a-c j)).mono
        (fun n h=>by change n≤a-c j at h; omega))
    have E := tendsto_finset_sum (Finset.univ : Finset (Fin m)) (fun j _=>signed_tendsto_zero (σ j) (H j))
    simpa only [Ω,Finset.sum_const_zero] using E
  have hv (n : ℕ) (s : State K d) : ‖v n s‖=1 := by
    simp only [v,norm_prod,signedValue_norm _ (single_norm d R u hu _ _ _),prod_const_one]
  have ht : ∀ᶠ n : ℕ in atTop,∀ s,v n s=1 := by
    filter_upwards [eventually_ge_atTop (Finset.univ.sup (fun j : Fin m=>(c j).toNat))] with n hn
    intro s
    apply prod_eq_one
    intro j _
    have H := le_sup (f:=fun j : Fin m=>(c j).toNat) (Finset.mem_univ j)
    change (c j).toNat≤_ at H
    rw [single_one_of_early d R u (c j) n s (by omega),signedValue_one]
  have hM (n : ℕ) (s : State K d) (e : I⊕Unit) :
      label d {0} Ω b n s e=∏ j,signedValue (σ j) (label d {c j} ω b n s e) := by
    cases s with
    | inl y =>
      cases e with
      | inl i =>
        simp only [label,phaseLabel,prod_singleton,Ω,zero_add]
        rw [character_total phase phase_zero phase_add]
        exact Finset.prod_congr rfl (fun j _=>phase_signed _ _ _)
      | inr _ => simp only [label,signedValue_one,prod_const_one]
    | inr _ => cases e <;> simp only [label,signedValue_one,prod_const_one]
  have hGauge (n : ℕ) (s : State K d) (e : I⊕Unit) (he : prob d p s e≠0) :
      PeakFlat.GaugedFiniteTransfer.gauge (next d R) (label d {0} Ω b) v n s e=L n s e := by
    rw [PeakFlat.GaugedFiniteTransfer.gauge,hM]
    simp only [v,L,←Finset.prod_mul_distrib,←Finset.prod_div_distrib,←signedValue_mul,←signedValue_div]
    refine Finset.prod_congr rfl (fun j _=>?_ )
    change signedValue (σ j) (PeakFlat.GaugedFiniteTransfer.gauge (next d R) (label d {c j} ω b) (single d R u (c j)) n s e)=_
    rw [local_phase_match p d R hd u hu ω b (c j) n s e he]
  have H := PeakFlat.ActualFourierTransferLimit.true_gauged_fourier_transfer_limit p A b ν hp hm hν d R hd
    Ω hΩ hΩD {0} v hv ht
  let B' n := step (prob d p) (next d R) (PeakFlat.GaugedFiniteTransfer.gauge (next d R) (label d {0} Ω b) v n)
    (labeled_nonnegative d p hp) (labeled_row d p hm) zero_le_one
    (gauge_unit_coefficient _ _ _ (fun a s e=>(label_unit d {0} Ω b a s e).le) hv n)
  have hB : B'=B := by
    funext n
    ext f s
    change (∑ e,(prob d p s e:ℂ)*PeakFlat.GaugedFiniteTransfer.gauge (next d R) (label d {0} Ω b) v n s e*f (next d R s e)) =
      ∑ e,(prob d p s e:ℂ)*L n s e*f (next d R s e)
    refine Finset.sum_congr rfl (fun e _=>?_ )
    by_cases he : prob d p s e=0
    · simp only [he,Complex.ofReal_zero,zero_mul]
    · rw [hGauge n s e he]
  change Tendsto (fun N=>products B' 0 N (fun _=>1)) atTop _ at H
  rw [hB] at H
  have H' := (tendsto_pi_nhds.mp H) (Sum.inl k)
  simpa only [timedFourier,timed,z,sum_singleton,Nat.cast_zero,neg_zero,add_zero,zero_add,v,single,sub_zero,Ω] using H'

#print axioms true_signed_local_phase_limit
end PeakFlat.SignedLocalClock
