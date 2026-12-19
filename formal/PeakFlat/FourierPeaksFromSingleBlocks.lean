import PeakFlat.EventuallyWindowRankOne
import PeakFlat.ActualLocalPhaseClock
import PeakFlat.OperatorPackingSpectrum

/-! The true geometric subset-sum peaks follow from the one-peak
central-block convergence and exponentially localized edge phases.
The representation and last-interval limit are actual Fourier ones. -/
noncomputable section
namespace PeakFlat.FourierPeaksFromSingleBlocks
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.Packing PeakFlat.TransitMarkovKernel
  PeakFlat.ActualMultifrequencyRenewal PeakFlat.ActualLocalPhaseClock
  PeakFlat.LabeledWindowRank PeakFlat.CentralTransferSandwich PeakFlat.UniformMultipeakTrim
  PeakFlat.EventuallyWindowRankOne PeakFlat.LabeledPhaseTransfer PeakFlat.RankOneProductLower
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

private theorem growth_clock_tendsto (a b : ℕ) (ha : 0<a) :
    Tendsto (fun n : ℕ=>a*n+b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop m] with n hn
  have ha' : 1≤a := by omega
  exact hn.trans ((show n≤a*n by
    simpa only [one_mul] using Nat.mul_le_mul_right n ha').trans (Nat.le_add_right _ _))

theorem actual_geometric_peaks_from_single_blocks
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K)
    {c s : ℝ} (hc : 0<c) (hs : 1<s) (hRadius : ∀ n : ℕ,‖ω n k‖=c*s^n)
    {C q t θ : ℝ} (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1) (ht : 0<t) (htθ : t<θ)
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (π : State K d→ℝ) (hπ : ∀ j,0≤π j) (hπ₁ : ∑ j,π j=1)
    (hL : (plain (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)).comp
      (projection π hπ hπ₁)=projection π hπ hπ₁)
    (hR : (projection π hπ hπ₁).comp
      (plain (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm))
      =projection π hπ hπ₁)
    (hCentral : Tendsto (fun r=>products
      (clipped (onePeak (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
        (localPhase d R u ω b) (fun n s e=>(local_phase_norm d R u ω b hu n s e).le))
        (plain (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)) r)
      0 (4*r+3)) atTop (𝓝 ((θ:ℂ) • projection π hπ hπ₁))) :
    ∃ (ξ : ℕ→V) (s' c' : ℝ),4≤s' ∧ 4≤c' ∧ (∀ n,‖ξ n‖=c'*s'^n) ∧
      ∀ F : Finset ℕ,t^F.card≤‖fourier ν (position ξ F)‖ := by
  classical
  let P := plain (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
  let A' := onePeak (prob d p) (next d R) (labeled_nonnegative d p hp) (labeled_row d p hm)
    (localPhase d R u ω b) (fun n s e=>(local_phase_norm d R u ω b hu n s e).le)
  let proj := projection π hπ hπ₁
  obtain ⟨δ,hδ,hRank⟩ := near_rank_one_product_lower π hπ hπ₁ ht htθ
  have hTrim : Tendsto (fun r=>trimCap C q (r+1)) atTop (𝓝 0) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).comp (tendsto_add_atTop_nat 1)
    have H' := (H.div_const (1-q)).const_mul 2
    have F := (H'.add ((H'.const_mul (2/(1-q))).const_mul 2)).const_mul C
    simpa only [Function.comp_apply,trimCap,zero_div,mul_zero,add_zero] using F
  have hClose : ∀ᶠ r : ℕ in atTop,‖products (clipped A' P r) 0 (4*r+3)-(θ:ℂ) • proj‖<δ/2 := by
    have H := (continuous_norm.tendsto ((θ:ℂ) • proj-(θ:ℂ) • proj)).comp
      (hCentral.sub_const ((θ:ℂ) • proj))
    rw [sub_self,norm_zero] at H
    exact H.eventually_lt_const (by positivity : 0<δ/2)
  have hS : Tendsto (fun r : ℕ=>s^(4*r+3)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hs).comp (growth_clock_tendsto 4 3 (by norm_num))
  have hC' : Tendsto (fun r : ℕ=>c*s^(2*r+1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hs).comp (growth_clock_tendsto 2 1 (by norm_num))).const_mul_atTop hc
  obtain ⟨r,⟨⟨hrE,hrC⟩,hrS⟩,hr₀⟩ := ((((hTrim.eventually_lt_const (by positivity : 0<δ/2)).and
    hClose).and (hS.eventually_ge_atTop 4)).and (hC'.eventually_ge_atTop 4)).exists
  let D := 4*r+3
  let m := 2*r+1
  let ξ (j : ℕ) := ω ((j*D+m:ℕ):ℤ) k
  refine ⟨ξ,s^D,c*s^m,hrS,hr₀,?_,?_⟩
  · intro n
    simp only [ξ,hRadius,pow_add,pow_mul]
    ring
  · intro F
    by_cases hF : F.Nonempty
    · have hinj : Set.InjOn (fun j : ℕ=>((j*D+m:ℕ):ℤ)) (↑F : Set ℕ) := by
        intro i _ j _ h
        change ((i*D+m:ℕ):ℤ)=((j*D+m:ℕ):ℤ) at h
        have H : i*D=j*D := by omega
        exact mul_right_cancel₀ (show D≠0 by dsimp [D]; omega) H
      have hSum : (∑ j∈clockSet r F,ω j k)=position ξ F := by
        change (∑ j∈F.image (fun j : ℕ=>((j*D+m:ℕ):ℤ)),ω j k) =
          ∑ j∈F,ω ((j*D+m:ℕ):ℤ) k
        exact Finset.sum_image hinj
      have hI := genuine_local_phase_packing_limit p A b ν hp hm hν d R hd ω hω hDecay
        (clockSet r F) u hu k
      rw [hSum] at hI
      apply ge_of_tendsto hI
      have HW := eventual_window_rank_factors (prob d p) (next d R)
        (labeled_nonnegative d p hp) (labeled_row d p hm) (localPhase d R u ω b)
        (fun n s e=>(local_phase_norm d R u ω b hu n s e).le)
        q C hq hq₁ hC hLoc proj (θ:ℂ) hL hR r F hF
      filter_upwards [HW] with N W
      obtain ⟨ms,hmLength,hmRank,hOps⟩ := W
      have hRank' : ∀ M∈ms,‖M-(θ:ℂ) • proj‖≤δ := by
        intro M hM
        refine (hmRank M hM).trans ?_
        change trimCap C q (r+1)+‖products (clipped A' P r) 0 (4*r+3)-(θ:ℂ) • proj‖≤δ
        linarith only [hrE,hrC]
      have H := hRank ms hRank' (Sum.inl k)
      rw [hmLength,←hOps] at H
      exact H
    · have he : F=∅ := not_nonempty_iff_eq_empty.mp hF
      rw [he]
      simp [position,PeakFlat.ActualFourierLaw.fourier,charFun_zero]

#print axioms actual_geometric_peaks_from_single_blocks
end PeakFlat.FourierPeaksFromSingleBlocks
