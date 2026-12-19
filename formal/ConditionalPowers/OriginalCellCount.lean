import ConditionalPowers.PrefixLocationBound
import ConditionalPowers.WindowFrostman
import ConditionalPowers.StoppedFloorCells
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Real
namespace ConditionalPowers.OriginalCellCount
open OrdinaryStop TransferStops StoppedAffineProduct BernoulliPrepend ClockFrames ClockComposition
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]

/-- Count only cells reached by an original address, never the far larger
syntactic alphabet of possible padded words. The polynomial is in the
terminal scale, with fixed leading constant. -/
theorem cells {k:ℕ} (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (M:ℝ) (hM:1≤M) (N:I→ℕ) (hN:∀ i x,log M≤elapsed (d i) x (N i))
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z:Addr A,‖fun i=>code i (z i)‖≤R)
    (P:(∀ i,T i)→L[ℝ] EuclideanSpace ℝ (Fin k)) (K:ℝ) (hK:0≤K) (hP:‖P‖≤K) :
    let W:=read d (fun _=>log M) N hN pad
    ∃ C:Finset (Fin k→ℤ),(∀ x:Addr A,StoppedFloorCells.tag (M • P (shift L b N pad (W x)))∈C) ∧
      (C.card:ℝ)≤(2*(K*(2*R))+3)^k*M^k := by
  intro W
  obtain ⟨C,hC,hcard⟩:=WindowFrostman.first_grid (0:EuclideanSpace ℝ (Fin k)) (K*(2*R)) M (by positivity) hM
  refine ⟨C,?_,hcard⟩
  intro x
  let v:=P (shift L b N pad (W x))
  have hv:‖v‖≤K*(2*R) := (P.le_opNorm _).trans (mul_le_mul hP (PrefixLocationBound.location L b code rec d hL M hM N hN pad R hr x)
    (norm_nonneg _) hK)
  have H:=hC v (by simpa only [Metric.mem_closedBall,dist_zero_right] using hv)
  have hg : TubeGridLabels.tag M⁻¹ v=StoppedFloorCells.tag (M • v) := by
    funext i
    change ⌊v i / M⁻¹⌋=⌊M*v i⌋
    rw [div_inv_eq_mul,mul_comm]
  exact hg ▸ H
#print axioms cells
end ConditionalPowers.OriginalCellCount
