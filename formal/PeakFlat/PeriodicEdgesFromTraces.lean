import PeakFlat.IntegerPeriodicTraceGauge
import PeakFlat.LocalizedDiscreteClock
import PeakFlat.CompletedTraceGauge

/-! An explicit rational-lattice trace certificate for each real lag
supplies a uniform exponentially accurate positive periodic phase
model. Trace existence itself is a separate arithmetic input. -/
noncomputable section
namespace PeakFlat.PeriodicEdgesFromTraces
open Filter Topology Finset
open PeakFlat.LocalizedDiscreteClock PeakFlat.IntegerPeriodicTraceGauge
open scoped RealInnerProductSpace
variable {V I K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I] [Fintype K]

private theorem pow_antitone_le_one {q : ℝ} (hq : 0≤q) (hq₁ : q≤1) {m n : ℕ} (hmn : m≤n) :
    q^n≤q^m := by
  nth_rw 1 [show n=m+(n-m) by omega]
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq₁)

private theorem norm_opposite_phase_error (x y : ℝ) :
    ‖PeakFlat.PhaseIntegerDistance.phase (x-y)-1‖=‖PeakFlat.PhaseIntegerDistance.phase (y-x)-1‖ := by
  rw [←PeakFlat.CompletedTraceGauge.phase_dist_eq,←PeakFlat.CompletedTraceGauge.phase_dist_eq,dist_comm]

private theorem positive_clock_bound_from_shift (f b : ℤ→ℂ)
    (hf : ∀ n,‖f n‖=1) (hb : ∀ n,‖b n‖=1)
    {q M : ℝ} (hq : 0<q) (hq₁ : q≤1) (hM : 0≤M) (N : ℕ)
    (hNear : ∀ n : ℕ,dist (f ((N:ℤ)+n)) (b ((N:ℤ)+n))≤M*q^n) :
    ∃ E≥0,∀ n : ℕ, ‖f ((n:ℤ)+1)-b ((n:ℤ)+1)‖≤E*q^n := by
  let E := (M+2)/q^N
  have hE : 0≤E := by dsimp [E]; positivity
  refine ⟨E,hE,?_⟩
  intro n
  by_cases hn : N≤n+1
  · let m := n+1-N
    have he : ((N:ℤ)+(m:ℤ))=(n:ℤ)+1 := by dsimp [m]; omega
    have hNM : n≤N+m := by dsimp [m]; omega
    have H := hNear m
    rw [he,dist_eq_norm] at H
    refine H.trans ?_
    have hPow := pow_antitone_le_one hq.le hq₁ hNM
    calc
      _ ≤ (M+2)*q^m := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq.le _)
      _ = E*q^(N+m) := by dsimp [E]; rw [pow_add]; field_simp
      _ ≤ E*q^n := mul_le_mul_of_nonneg_left hPow hE
  · have hn' : n≤N := by omega
    have hPow := pow_antitone_le_one hq.le hq₁ hn'
    have hbnd := norm_sub_le (f ((n:ℤ)+1)) (b ((n:ℤ)+1))
    rw [hf,hb] at hbnd
    calc
      _ ≤ 2 := hbnd.trans_eq (by norm_num)
      _ ≤ M+2 := le_add_of_nonneg_left hM
      _ = E*q^N := by dsimp [E]; field_simp
      _ ≤ E*q^n := mul_le_mul_of_nonneg_left hPow hE

def phaseLag (ω : ℤ→K→V) (b : I→V) (L : ℕ) (k : K) (i : I) (n : ℕ) : ℝ :=
  inner ℝ (b i) (ω n k)-inner ℝ (b i) (ω ((n:ℤ)+L) k)

theorem actual_periodic_edges_of_trace_certificates (ω : ℤ→K→V) (b : I→V)
    (L : ℕ) (hL : 0<L) {q : ℝ} (hq : 0<q) (hq₁ : q<1)
    (hSq : ∀ k i,Summable (fun n : ℕ=>‖PeakFlat.PhaseIntegerDistance.phase
      (-phaseLag ω b L k i n)-1‖^2))
    (hTrace : ∀ k i,∃ (D : ℕ) (C : ℝ) (trace : ℕ→ℝ),0<D ∧ 0≤C ∧
      (∀ n,∃ u : ℤ,trace n=(u:ℝ)/(D:ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,|phaseLag ω b L k i n-trace n|≤C*q^n) :
    positivePeriodicEdges ω b := by
  have hB (k : K) (i : I) : ∃ (B : ℤ→ℂ) (E : ℝ),
      0≤E ∧ Function.Periodic B (L:ℤ) ∧
      ∀ n : ℕ,‖PeakFlat.LowPassSchwartz.phase (ω ((n:ℤ)+1) k) (b i)-B ((n:ℤ)+1)‖≤E*q^n := by
    let f (n : ℤ) := inner ℝ (b i) (ω n k)
    obtain ⟨D,C,tr,hD,hC,hTr,hErr⟩ := hTrace k i
    have hSq' : Summable (fun n : ℕ=>‖PeakFlat.PhaseIntegerDistance.phase
      (f n-f ((n:ℤ)+L))-1‖^2) := by
      convert hSq k i using 1
      funext n
      rw [show -phaseLag ω b L k i n=f ((n:ℤ)+L)-f n by dsimp [phaseLag,f]; ring]
      rw [norm_opposite_phase_error (f n) (f ((n:ℤ)+L))]
    obtain ⟨N,B,hPeriod,hUnit,hNear,_⟩ := integer_periodic_gauge_of_completed_trace f L D hL hD
      tr hTr hC hq.le hq₁ hErr hSq'
    let M := 2*Real.pi*C/(1-q^L)
    have hM : 0≤M := div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hq.le hq₁.le))
    obtain ⟨E,hE,h⟩ := positive_clock_bound_from_shift _ B
      (fun x=>PeakFlat.CompletedTraceGauge.phase_norm (f x)) hUnit hq hq₁.le hM N hNear
    refine ⟨B,E,hE,hPeriod,?_⟩
    intro n
    unfold PeakFlat.LowPassSchwartz.phase PeakFlat.PhaseIntegerDistance.phase at *
    have he : (↑(2*Real.pi*inner ℝ (b i) (ω ((n:ℤ)+1) k)):ℂ)*Complex.I =
      (f ((n:ℤ)+1):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by dsimp [f]; push_cast; ring
    rw [he]
    exact h n
  choose B E hE hPeriod hNear using hB
  let M := ∑ k,∑ i,E k i
  have hM : 0≤M := sum_nonneg (fun k _=>sum_nonneg (fun i _=>hE k i))
  refine ⟨fun n k i=>B k i n,L,M,q,hL,hM,hq,hq₁,hPeriod,?_⟩
  intro n k i
  refine (hNear k i n).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq.le _))
  exact (single_le_sum (fun j _=>hE k j) (mem_univ i)).trans
    (single_le_sum (fun l _=>sum_nonneg (fun j _=>hE l j)) (mem_univ k))

#print axioms actual_periodic_edges_of_trace_certificates
end PeakFlat.PeriodicEdgesFromTraces
