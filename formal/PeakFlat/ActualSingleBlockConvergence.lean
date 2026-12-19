import PeakFlat.ActualSingleClockLimit
import PeakFlat.TrueSinglePeakProbe
import PeakFlat.IdentifyRenewalLimit
import PeakFlat.TimedUnweightedTransfer

/-! Derive the one-peak rank-one limit from a genuine localized
clock's normalized peak height and its exponential edge errors. -/
noncomputable section
namespace PeakFlat.ActualSingleBlockConvergence
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.ActualLocalPhaseClock PeakFlat.ActualSingleClockLimit
  PeakFlat.PaddedPhaseGauge PeakFlat.MultifrequencyGaugeProduct
  PeakFlat.LabeledWindowRank PeakFlat.LabeledPhaseTransfer PeakFlat.CentralTransferSandwich
  PeakFlat.TrueSinglePeakProbe PeakFlat.IdentifyRenewalLimit PeakFlat.TimedUnweightedTransfer
  PeakFlat.RankOneProductLower PeakFlat.PositiveMarkovPowers
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

private def coordinate {S : Type*} [Fintype S] (s : S) : (S→ℂ)→L[ℂ] ℂ :=
  let f : (S→ℂ)→ₗ[ℂ]ℂ := ⟨⟨fun x=>x s,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  f.mkContinuous 1 (fun v=>by simpa only [one_mul] using norm_le_pi_norm v s)

private theorem coordinate_norm {S : Type*} [Fintype S] (s : S) : ‖coordinate s‖≤1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (fun v=>by simpa only [one_mul] using norm_le_pi_norm v s)

theorem actual_central_block_tendsto (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) (θ : ℂ)
    (hHeight : Tendsto (fun n : ℕ=>fourier ν (ω n k)/u n k) atTop (𝓝 θ))
    {C q : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j)
    (π : State K d→ℝ) (hπ : ∀ j,0≤π j) (hπ₁ : ∑ j,π j=1)
    (hπP : ∀ j,∑ i,π i*kernel d R p i j=π j) :
    Tendsto (fun r=>products
      (clipped (onePeak (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
        (localPhase d R u ω b) (fun n s e=>(local_phase_norm d R u ω b hu n s e).le))
        (plain (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)) r)
      0 (4*r+3)) atTop (𝓝 (θ • projection π hπ hπ₁)) := by
  letI : Nonempty (State K d) := ⟨Sum.inl k⟩
  let P := plain (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
  let B := onePeak (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
    (localPhase d R u ω b) (fun n s e=>(local_phase_norm d R u ω b hu n s e).le)
  let proj := projection π hπ hπ₁
  let v : State K d→ℂ := fun _=>1
  let eval : (State K d→ℂ)→L[ℂ] ℂ := coordinate (Sum.inl k)
  let mean := eval.comp proj
  let Z (m : ℕ) (s : State K d) := timedFourier ν {(m:ℤ)} d R ω 0 s/single d R u m 0 s
  obtain ⟨hB,hP,hDiff⟩ := norms_of_labeled_one_peak (prob d p) (next d R)
    (labeled_nonnegative d p hp) (labeled_row d p hm) (localPhase d R u ω b)
    (fun n s e=>(local_phase_norm d R u ω b hu n s e).le) q C hq.le hC hLoc
  have hProj : ‖proj‖≤1 := projection_norm π hπ hπ₁
  have hv : ‖v‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _=>by simp [v])
  have hPv : P v=v := by
    ext s
    change unweighted p d R hp hm v s=v s
    rw [unweighted_eq_kernel]
    change (∑ j,(kernel d R p s j:ℂ)*1)=1
    have H : (∑ j,(kernel d R p s j:ℂ))=1 := by exact_mod_cast kernel_row_mass d R p hm s
    simpa only [mul_one] using H
  have hEv : ‖eval‖≤1 := coordinate_norm _
  have hπv : eval (proj v)=1 := by
    change (∑ j,(π j:ℂ)*1)=1
    have H : (∑ j,(π j:ℂ))=1 := by exact_mod_cast hπ₁
    simpa only [mul_one] using H
  have hPr (x : State K d→ℂ) : proj x=(mean x) • v := by
    ext i
    change PeakFlat.MarkovMinorization.weighted π x=PeakFlat.MarkovMinorization.weighted π x*1
    rw [mul_one]
  have hLim (m : ℕ) : Tendsto (fun N=>products (raw B m) 0 N v) atTop (𝓝 (Z m)) :=
    actual_single_clock_complex_limit p A b ν hp hm hν d R hd ω hω hDecay u hu m
  have hProbe : Tendsto (fun m=>eval (Z m)) atTop (𝓝 θ) := by
    apply hHeight.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hM
    change fourier ν (ω m k)/u m k=
      fourier ν (∑ j∈({(m:ℤ)} : Finset ℤ),ω (j+(-(0:ℕ):ℤ)) k)/
        padGauge u ((m:ℤ)-(0:ℕ)) k
    have h0 : 0<(m:ℤ) := by omega
    simp only [Nat.cast_zero,neg_zero,add_zero,sub_zero,sum_singleton,padGauge,if_pos h0]
  obtain ⟨δ,hδ,hδ₁,H⟩ := unweighted_products_near_projection p d R hp hm D hPos π hπ hπ₁ hπP
  have hMix : Tendsto (fun n=>products (fun _=>P) 0 n) atTop (𝓝 proj) :=
    geometric_block_limit _ _ D hD (sub_nonneg.mpr hδ₁) (by linarith) (H 0)
  have hRaw := true_single_peak_block_tendsto B P proj v mean eval θ hB hP hProj hv hEv hπv hPr C q
    hC hq.le hq₁ hDiff hMix
    (true_central_block_probe_tendsto B P v eval Z θ hB hP hv hPv hEv C q hC hq hq₁ hDiff hLim hProbe)
  rw [Metric.tendsto_nhds] at hRaw ⊢
  intro ε hε
  have hTail := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).comp (tendsto_add_atTop_nat 1)
  have hTail' : Tendsto (fun r : ℕ=>C*(2*(q^(r+1)/(1-q)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_div,mul_zero] using
      ((hTail.div_const (1-q)).const_mul 2).const_mul C
  filter_upwards [hRaw (ε/2) (by positivity),
    hTail'.eventually_lt_const (show 0<ε/2 by positivity)] with r hRaw' hTrim
  have h := trim_local_center_block B P hB hP C q hC hq.le hq₁ hDiff r
  change dist (products (clipped B P r) 0 (4*r+3)) (θ • proj) < ε
  have ht := dist_triangle (products (clipped B P r) 0 (4*r+3))
    (products (raw B (2*r+1)) 0 (4*r+3)) (θ • proj)
  have h₁ : dist (products (clipped B P r) 0 (4*r+3))
    (products (raw B (2*r+1)) 0 (4*r+3)) < ε/2 := by
    rw [dist_comm,dist_eq_norm]
    exact h.trans_lt hTrim
  exact ht.trans_lt ((add_lt_add h₁ hRaw').trans_eq (by ring))

#print axioms actual_central_block_tendsto
end PeakFlat.ActualSingleBlockConvergence
