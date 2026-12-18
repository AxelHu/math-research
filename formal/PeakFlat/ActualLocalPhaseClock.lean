import PeakFlat.ActualMultiGaugePacking
import PeakFlat.LabeledWindowRank

/-! The gauged phase at a timed state depends on the clock offset from
its peak. Positive-weight deterministically-transiting edges have
unit phase exactly; the dummy zero-weight edges may also be set to one. -/
noncomputable section
namespace PeakFlat.ActualLocalPhaseClock
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.PaddedPhaseGauge PeakFlat.MultifrequencyGaugeProduct
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {K I : Type*}

def localPhase (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ) (ω : ℤ→K→V) (b : I→V) (m : ℤ) :
    State K d→(I⊕Unit)→ℂ
  | .inl k,.inl i => edgeGauge d R (fun n k i=>phase (ω n k) (b i)) u m k i
  | _,_ => 1

theorem local_phase_norm (d : I→ℕ) (R : I→Equiv.Perm K) (u : ℤ→K→ℂ) (ω : ℤ→K→V)
    (b : I→V) (hu : ∀ n k,‖u n k‖=1) (m : ℤ) (s : State K d) (e : I⊕Unit) :
    ‖localPhase d R u ω b m s e‖=1 := by
  cases s <;> cases e <;> simp only [localPhase,norm_one,edge_gauge_norm _ _ _ _ hu (fun _ _ _=>phase_norm _ _)]

theorem local_phase_match (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i)
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (ω : ℤ→K→V) (b : I→V)
    (j : ℤ) (n : ℕ) (s : State K d) (e : I⊕Unit) (hPos : prob d p s e≠0) :
    PeakFlat.GaugedFiniteTransfer.gauge (next d R) (label d {j} ω b) (single d R u j) n s e =
      localPhase d R u ω b (j-n) s e := by
  classical
  cases s with
  | inl k =>
      cases e with
      | inl i =>
          simp only [PeakFlat.GaugedFiniteTransfer.gauge,next,label,phaseLabel,prod_singleton,single,
            Nat.cast_add,Nat.cast_one,←sub_sub,localPhase,edgeGauge]
          rw [timed_launch d R (padGauge u) hd,sub_add_cancel]
          rfl
      | inr r =>
          exact (hPos rfl).elim
  | inr ts =>
      have he (e' : I⊕Unit) : next d R (Sum.inr ts) e'=advance d R ts := by cases e' <;> rfl
      have hl (e' : I⊕Unit) : label d {j} ω b n (Sum.inr ts) e'=1 := by cases e' <;> rfl
      have H : single d R u j (n+1) (advance d R ts)=single d R u j n (Sum.inr ts) := by
        unfold single
        rw [timed_advance]
        congr 1
        push_cast
        ring
      have H₀ : single d R u j n (Sum.inr ts)≠0 := by
        intro h; simpa only [h,norm_zero,zero_ne_one] using single_norm d R u hu j n (Sum.inr ts)
      have hLoc : localPhase d R u ω b (j-n) (Sum.inr ts) e=1 := by cases e <;> rfl
      simp only [PeakFlat.GaugedFiniteTransfer.gauge,he,hl,one_mul,H,div_self H₀,hLoc]

variable [Fintype I] [Fintype K] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem genuine_local_phase_packing_limit (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0)) (J : Finset ℤ)
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) :
    let B := PeakFlat.LabeledWindowRank.multi (prob d p) (next d R)
      (labeled_nonnegative d p hp) (labeled_row d p hm) (localPhase d R u ω b)
      (fun n s e=>(local_phase_norm d R u ω b hu n s e).le) J
    Tendsto (fun N=>‖PeakFlat.LabeledPhaseTransfer.products B 0 N (fun _=>1) (Sum.inl k)‖)
      atTop (𝓝 ‖fourier ν (∑ j∈J,ω j k)‖) := by
  intro B
  let c n j := PeakFlat.GaugedFiniteTransfer.gauge (next d R) (label d {j} ω b) (single d R u j) n
  have hNorm n s e : ‖∏ j∈J,c n j s e‖≤1 :=
    PeakFlat.MultipeakTransferBound.product_phase_norm_le_one J _ (fun j=>
      PeakFlat.GaugedFiniteTransfer.gauge_unit_coefficient _ _ _
        (fun n s e=>(label_unit d {j} ω b n s e).le) (single_norm d R u hu j) _ _ _)
  let B' n := PeakFlat.LabeledPhaseTransfer.step (prob d p) (next d R)
    (fun s e=>∏ j∈J,c n j s e) (labeled_nonnegative d p hp) (labeled_row d p hm) zero_le_one (hNorm n)
  have hlim : Tendsto (fun N=>‖PeakFlat.LabeledPhaseTransfer.products B' 0 N (fun _=>1) (Sum.inl k)‖)
      atTop (𝓝 ‖fourier ν (∑ j∈J,ω j k)‖) :=
    PeakFlat.ActualMultiGaugePacking.actual_product_phase_fourier_limit p A b ν hp hm hν d R hd ω hω hDecay J u hu k
  have hEq : B'=B := by
    funext n
    ext v s
    change (∑ e,(prob d p s e:ℂ)*(∏ j∈J,c n j s e)*v (next d R s e)) =
      ∑ e,(prob d p s e:ℂ)*(∏ j∈J,localPhase d R u ω b (j-n) s e)*v (next d R s e)
    refine sum_congr rfl fun e _=>?_
    by_cases h : prob d p s e=0
    · simp only [h,Complex.ofReal_zero,zero_mul]
    · rw [show (∏ j∈J,c n j s e)=(∏ j∈J,localPhase d R u ω b (j-n) s e) from
        prod_congr rfl (fun j _=>local_phase_match p d R hd u hu ω b j n s e h)]
  simpa only [hEq] using hlim

#print axioms genuine_local_phase_packing_limit
end PeakFlat.ActualLocalPhaseClock
