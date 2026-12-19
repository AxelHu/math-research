import PeakFlat.ActualLocalPhaseClock
import PeakFlat.ActualGaugedRenewalMixing
import PeakFlat.PositiveMarkovPowers
import PeakFlat.FiniteStationaryProbability
import PeakFlat.IdentifyRenewalLimit
import PeakFlat.RealizedGaugeCocycle

/-! The periodic edge approximation produces the normalized true
Fourier height and an exponentially localized physical-clock gauge.
The phase of the common complex limit can be fixed by multiplying
the gauge by one unit number, without changing late edge ratios. -/
noncomputable section
namespace PeakFlat.QuantitativeLocalizedGauge
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.LowPassSchwartz PeakFlat.ActualLocalPhaseClock
  PeakFlat.PaddedPhaseGauge PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
  PeakFlat.FiniteStationaryProbability PeakFlat.ActualGaugedRenewalMixing
  PeakFlat.RealizedGaugeCocycle PeakFlat.IdentifyRenewalLimit PeakFlat.RenewalWordSummability
  PeakFlat.PrimitiveMarkovBlocks
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {I K : Type*} [Fintype I] [Fintype K] [Nonempty K]

private theorem clock_toNat_tendsto : Tendsto Int.toNat atTop atTop := by
  refine tendsto_atTop.mpr fun n=>?_
  filter_upwards [eventually_ge_atTop (n:ℤ)] with m hm
  omega

private theorem clock_nat_limit {E : Type*} [TopologicalSpace E] (f : ℤ→E) (x : E)
    (h : Tendsto (fun n : ℕ=>f n) atTop (𝓝 x)) : Tendsto f atTop (𝓝 x) := by
  apply (h.comp clock_toNat_tendsto).congr'
  filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
  simp only [Function.comp_apply,Int.toNat_of_nonneg hn]

theorem quantitative_localized_gauge_of_periodic_edges
    (ν : Measure V) [IsProbabilityMeasure ν] (p : I→ℝ) (A : I→V→L[ℝ] V) (b : I→V)
    (hp : ∀ i,0<p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (θ : ℝ) (hθ : 0<θ)
    (hM : ∀ k,Tendsto (fun n : ℕ=>‖fourier ν (ω n k)‖) atTop (𝓝 θ))
    (B : ℤ→K→I→ℂ) (L : ℕ) (hL : 0<L)
    (hPeriodic : ∀ k i,Function.Periodic (fun n=>B n k i) (L:ℤ))
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j)
    (T : ℕ) (hT : ∀ i,d i≤T) {C q : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hApprox : ∀ n : ℕ,∀ k i,‖phase (ω ((n:ℤ)+1) k) (b i)-B ((n:ℤ)+1) k i‖≤C*q^n)
    (hEarly : ∀ n k i,n≤0 → ‖phase (ω n k) (b i)-1‖≤C*q^n.natAbs) :
    ∃ (u : ℤ→K→ℂ) (E M σ : ℝ),0<E ∧ 0≤M ∧ 0<σ ∧ σ<1 ∧ (∀ n k,‖u n k‖=1) ∧
      (∀ (n : ℕ) k,‖fourier ν (ω n k)/u n k-(θ:ℂ)‖≤M*σ^(n/D)) ∧
      (∀ n s e,‖localPhase d R u ω b n s e-1‖≤E*q^n.natAbs) := by
  let z (n : ℤ) (k : K) := fourier ν (ω n k)
  let a (n : ℤ) (k : K) (i : I) := phase (ω n k) (b i)
  have hRec (n : ℤ) (k : K) : z n k=∑ i,(p i:ℂ)*(a n k i*z (n-d i) (R i k)) := by
    change fourier ν (ω n k)=_
    rw [fourier_similarity_equation univ p A b ν (fun i _=>(hp i).le) hν]
    simp only [a,z,hω,mul_assoc]
  have hz (n : ℤ) (k : K) : ‖z n k‖≤1 := fourier_norm_le_one _ _
  have ha (n : ℤ) (k : K) (i : I) : ‖a n k i‖=1 := phase_norm _ _
  have hApp (k : K) (i : I) : Tendsto (fun n : ℤ=>a n k i-B n k i) atTop (𝓝 0) := by
    apply clock_nat_limit
    have hTail : Tendsto (fun n : ℕ=>a ((n:ℤ)+1) k i-B ((n:ℤ)+1) k i) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n=>hApprox n k i) (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul C)
    exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [Nat.cast_add,Nat.cast_one] using hTail)
  obtain ⟨u,_f,_hf,hu,_hU,hg⟩ := realized_unit_cocycle z θ hθ hz
    (fun k=>clock_nat_limit _ _ (hM k)) d R a B L hL hPeriodic hApp
    (renewal_edge_summable p d R z a hm hp hz ha (fun n k=>(hRec n k).symm))
  let P := kernel d R p
  obtain ⟨π,hπ,hπSum,hπInv⟩ := finite_stationary_probability P
    (kernel_nonneg d R p (fun i=>(hp i).le)) (kernel_row_mass d R p hm)
  obtain ⟨c,E,σ,_hE,hσ,hσ₁,hConv⟩ := gauged_renewal_mixes p d R hd (fun i=>(hp i).le) hm
    z u a B hz hu hg hRec hC hq.le hq₁ hApprox (power P D) π hπ hπSum hPos
    (power_rows P (kernel_row_mass d R p hm) D) (power_stationary P π hπInv D)
    D hD (power_step_eq_iterate P D)
  have hConv' (k : K) : Tendsto (fun n : ℕ=>z n k/u n k) atTop (𝓝 c) :=
    geometric_block_limit (fun n=>z n k/u n k) c D hD hσ.le hσ₁ (fun n=>hConv n k)
  have hc : ‖c‖=θ := by
    let k : K := Classical.choice ‹Nonempty K›
    have h := (hConv' k).norm
    simp only [norm_div,hu,div_one] at h
    exact tendsto_nhds_unique h (hM k)
  let unitScalar := c/(θ:ℂ)
  have hunitScalar : ‖unitScalar‖=1 := by
    simp [unitScalar,hc,Complex.norm_real,Real.norm_of_nonneg hθ.le,hθ.ne']
  let v (n : ℤ) (k : K) := u n k*unitScalar
  have hv : ∀ n k,‖v n k‖=1 := by simp [v,hu,hunitScalar]
  have hgv (n : ℤ) (k : K) (i : I) : v n k=B n k i*v (n-d i) (R i k) := by
    simpa only [v,mul_assoc] using congrArg (·*unitScalar) (hg n k i)
  have hHeight (n : ℕ) (k : K) : ‖z n k/v n k-(θ:ℂ)‖≤E*σ^(n/D) := by
    have hc₀ : c≠0 := norm_pos_iff.mp (by rw [hc]; exact hθ)
    have he : c/unitScalar=(θ:ℂ) := by dsimp [unitScalar]; field_simp
    rw [←he]
    change ‖z n k/(u n k*unitScalar)-c/unitScalar‖≤_
    rw [div_mul_eq_div_div,←sub_div,norm_div,hunitScalar,div_one]
    exact hConv n k
  have hLate (n : ℤ) (k : K) (i : I) (hn : (T:ℤ)<n) :
      ‖a n k i-B n k i‖≤(C/q+C)*q^n.natAbs := by
    let m := (n-1).toNat
    have hN : (m:ℤ)+1=n := by dsimp [m]; omega
    have hAbs : n.natAbs=m+1 := by omega
    have H := hApprox m k i
    rw [hN] at H
    refine H.trans ?_
    rw [hAbs,pow_succ]
    have he : C*q^m=(C/q)*(q^m*q) := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity)
  have hEarly' (n : ℤ) (k : K) (i : I) (hn : n≤0) :
      ‖a n k i-1‖≤(C/q+C)*q^n.natAbs :=
    (hEarly n k i hn).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (pow_nonneg hq.le _))
  obtain ⟨E',hE',hLoc⟩ := genuine_edge_exponential_localization d R a B v hv ha hgv T hT q
    (C/q+C) hq hq₁.le (by positivity) hLate hEarly'
  refine ⟨v,E',E,σ,hE',_hE,hσ,hσ₁,hv,hHeight,?_⟩
  intro n s e
  cases s <;> cases e <;> simp only [localPhase,sub_self,norm_zero]
  · exact hLoc _ _ _
  all_goals positivity

#print axioms quantitative_localized_gauge_of_periodic_edges
end PeakFlat.QuantitativeLocalizedGauge
