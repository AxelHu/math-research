import PeakFlat.ActualSingleClockLimit
import PeakFlat.QuantitativeBlockRank
import PeakFlat.IndependentBlockMean
import PeakFlat.TrueSinglePeakProbe
import PeakFlat.IdentifyRenewalLimit
import PeakFlat.TimedUnweightedTransfer

/-! Derive the one-peak rank-one limit from a genuine localized
clock's normalized peak height and its exponential edge errors. -/
noncomputable section
namespace PeakFlat.ActualQuantitativeClockRows
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.TransitMarkovKernel PeakFlat.ActualLocalPhaseClock PeakFlat.ActualSingleClockLimit
  PeakFlat.PaddedPhaseGauge PeakFlat.MultifrequencyGaugeProduct
  PeakFlat.LabeledWindowRank PeakFlat.LabeledPhaseTransfer PeakFlat.CentralTransferSandwich
  PeakFlat.TrueSinglePeakProbe PeakFlat.IdentifyRenewalLimit PeakFlat.TimedUnweightedTransfer
  PeakFlat.RankOneProductLower PeakFlat.PositiveMarkovPowers PeakFlat.QuantitativeBlockRank
  PeakFlat.LocalClockTailError PeakFlat.IndependentBlockMean PeakFlat.FiniteClockPaths
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

private def coordinate {S : Type*} [Fintype S] (s : S) : (S→ℂ)→L[ℂ] ℂ :=
  let f : (S→ℂ)→ₗ[ℂ]ℂ := ⟨⟨fun x=>x s,fun _ _=>rfl⟩,fun _ _=>rfl⟩
  f.mkContinuous 1 (fun v=>by simpa only [one_mul] using norm_le_pi_norm v s)

private theorem coordinate_norm {S : Type*} [Fintype S] (s : S) : ‖coordinate s‖≤1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (fun v=>by simpa only [one_mul] using norm_le_pi_norm v s)

theorem actual_raw_block_geometric_row (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) (θ : ℂ)
    {M τ : ℝ} (hM : 0≤M) (hτ : 0≤τ) (hτ₁ : τ<1)
    {C q : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j)
    (hHeight : ∀ n : ℕ,‖fourier ν (ω n k)/u n k-θ‖≤M*τ^(n/D))
    (π : State K d→ℝ) (hπ : ∀ j,0≤π j) (hπ₁ : ∑ j,π j=1)
    (hπP : ∀ j,∑ i,π i*kernel d R p i j=π j) :
    ∃ C'>0,∃ γ∈Set.Ioo (0:ℝ) 1,∀ (r : ℕ) (s : State K d),
      ‖singleComplexMean (prob d p) (next d R) (fun t=>localPhase d R u ω b ((2*r+1:ℕ)-(t:ℤ)))
        0 (stride r) s-θ‖≤C'*γ^(r/D) := by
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
  have hProbe (r : ℕ) : ‖eval (Z (2*r+1))-θ‖≤M*τ^((2*r+1)/D) := by
    have h := hHeight (2*r+1)
    change ‖fourier ν (∑ j∈({((2*r+1:ℕ):ℤ)} : Finset ℤ),ω (j+(-(0:ℕ):ℤ)) k)/
      padGauge u (((2*r+1:ℕ):ℤ)-(0:ℕ)) k-θ‖≤_
    have me : 0<((2*r+1:ℕ):ℤ) := by positivity
    simpa only [Nat.cast_zero,neg_zero,add_zero,sub_zero,sum_singleton,padGauge,if_pos me] using h
  obtain ⟨δ,hδ,hδ₁,H⟩ := unweighted_products_near_projection p d R hp hm D hPos π hπ hπ₁ hπP
  obtain ⟨M',hM',γ,hγ,hRaw⟩ := central_blocks_geometric_rank_one B P proj v mean eval Z θ hB hP hProj hv hPv
    hEv hπv hPr hC hq hq₁ hDiff D hD (by norm_num : (0:ℝ)≤2) (sub_nonneg.mpr hδ₁)
    (by linarith only [hδ]) (H 0) hM hτ hτ₁ hLim hProbe
  have hProjv : proj v=v := by
    rw [hPr]
    have hm' : mean v=1 := hπv
    rw [hm',one_smul]
  refine ⟨M',hM',γ,hγ,fun r s=>?_ ⟩
  let BR := products (raw B (2*r+1)) 0 (4*r+3)
  have hRow : BR v s=
      singleComplexMean (prob d p) (next d R) (fun t=>localPhase d R u ω b ((2*r+1:ℕ)-(t:ℤ)))
        0 (stride r) s := by
    have hE := complex_path_transfer (prob d p) (next d R)
      (labeled_nonnegative d p hp) (labeled_row d p hm)
      (fun t=>localPhase d R u ω b ((2*r+1:ℕ)-(t:ℤ)))
      (fun t x e=>(local_phase_norm d R u ω b hu _ _ _).le) 0 (stride r) v s
    simpa only [BR,stride,raw,B,onePeak,singleComplexMean,v,mul_one] using hE
  rw [←hRow]
  have H' := norm_le_pi_norm ((BR-θ • proj) v) s
  have hEv' : ((BR-θ • proj) v) s=BR v s-θ := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,hProjv]
    simp only [Pi.sub_apply,Pi.smul_apply,v,smul_eq_mul,mul_one]
  rw [hEv'] at H'
  exact H'.trans (((BR-θ • proj).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hRaw r)))

#print axioms actual_raw_block_geometric_row
end PeakFlat.ActualQuantitativeClockRows
