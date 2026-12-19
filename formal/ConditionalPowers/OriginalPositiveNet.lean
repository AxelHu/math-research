import ConditionalPowers.OriginalDyadicRootContent
import ConditionalPowers.OriginalDyadicStops
import ConditionalPowers.OriginalDyadicDecode
import ConditionalPowers.OriginalCylinderCapacity
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology MeasureTheory Measure Metric
open scoped ENNReal NNReal BigOperators
namespace ConditionalPowers.OriginalPositiveNet
open OriginalFrostmanDyadic OriginalSymbolicCylinders OriginalDyadicNet OriginalDyadicRootContent
open OriginalFrostmanFront OriginalDyadicDecode OriginalDyadicStops OriginalCylinderCapacity TubeGridLabels
local instance {b:ℕ}:MetricSpace (ℕ→Bits b):=TopologicalSpace.metrizableSpaceMetric (ℕ→Bits b)
theorem cover_bound {b:ℕ} {K:Set (E b)} (R:ℝ) (pos:0<R) (i:Index b) (q:ℝ) (qp:0≤q) (br:1≤q*Fintype.card (Bits b))
    (M:OuterMeasure (E b)) (C:ℝ≥0∞) (caps:∀ w,M (cell K R i w)≤C*ENNReal.ofReal (q^w.length))
    {U:Set (ℕ→Bits b)} (opened:IsOpen U) (inc:decode i R ⁻¹' K⊆U):
    M (cell K R i [])≤C*ENNReal.ofReal (cost cyl q U []):=by
  classical
  let m:=fun w:List (Bits b)=>cost cyl q U w
  let sat:=fun w=>m w=1
  let T:=fun (n:ℕ) (j:Words (Bits b) n)=>if hit sat [] n j then cell K R i (label n j []) else ∅
  have cover:cell K R i []⊆⋃ n:ℕ,⋃ j:Words (Bits b) n,T n j:=by
    intro x hx
    have root:tag R x=i:=by simpa [side,key] using hx.2
    let α:=path R x
    have coded:decode i R α=x:=by rw [←root];exact inverse pos x
    have hU:α∈U:=inc (by change decode i R α∈K;rw [coded];exact hx.1)
    obtain ⟨N,whole⟩:=basic hU opened
    have reached:sat (pref α (0+N)):=by
      dsimp [sat,m];rw [zero_add];exact le_antisymm (cost_bounds cyl qp _ _).2 (by rw [←full cyl nest br _ whole 0];exact depth_le _ qp _ _ 0)
    obtain ⟨n,j,paid,belongs⟩:=first sat α [] (by trivial) N reached
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨j,?_⟩⟩
    simp only [T,if_pos paid];refine ⟨hx.1,?_⟩
    have eq:pref α (label n j []).length=label n j []:=(member _ _).mp belongs
    rw [←root,←tags R x,show pref (path R x) (label n j []).length=label n j [] from eq]
  have level (n:ℕ):M (⋃ j:Words (Bits b) n,T n j)≤C*ENNReal.ofReal (charge sat q [] n):=by
    refine (measure_iUnion_le (μ:=M) _).trans ?_;rw [tsum_fintype]
    rw [charge,ENNReal.ofReal_sum_of_nonneg (fun j _=>ite_nonneg (pow_nonneg qp _) le_rfl),Finset.mul_sum]
    apply Finset.sum_le_sum;intro j _;by_cases h:hit sat [] n j
    · simpa [T,h,len] using caps (label n j [])
    · simp [T,h]
  exact (measure_mono cover).trans ((measure_iUnion_le (μ:=M) _).trans ((ENNReal.tsum_le_tsum level).trans (by
    rw [ENNReal.tsum_mul_left];gcongr;exact total m q qp (fun w=>(cost_bounds cyl qp _ w).1) (recurrence cyl nest qp br U) [])))
/-- Positive geometric Hausdorff measure forces positive net capacity on one lifted genuine cube, even for noncompact Borel sets. -/
theorem positive {b:ℕ} {K:Set (E b)} {p:ℝ} (hp:0≤p) (pb:p≤b) (mass:hausdorffMeasure p K≠0):
    ∃ (R:ℝ) (i:Index b),0<R ∧ 0<reg (rate p) (decode i R ⁻¹' K):=by
  classical
  obtain ⟨M,R,i,C,pos,fin,yes,cap⟩:=source hp mass
  let B:=decode i R ⁻¹' K
  let m:=M (cell K R i [])
  have qp:0≤rate p:=(rate_pos p).le
  have bd (U:OriginalOpenCapacity.OpenOver B):m≤C*ENNReal.ofReal (cost cyl (rate p) U.val []):=cover_bound R pos i _ qp (enough b pb) M C cap U.property.1 U.property.2
  have mf:m≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top fin ENNReal.ofReal_ne_top) (cap [])
  have mz:0<m.toReal:=ENNReal.toReal_pos yes mf
  have e:m.toReal/(C.toReal+1)≤reg (rate p) B:=by
    apply le_ciInf;intro U
    have out:=ENNReal.toReal_mono (ENNReal.mul_ne_top fin ENNReal.ofReal_ne_top) (bd U)
    have non:= (cost_bounds cyl qp U.val []).1
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal non] at out
    apply (div_le_iff₀ (by positivity)).mpr;linarith
  exact ⟨R,i,pos,(div_pos mz (by positivity)).trans_le e⟩
#print axioms positive
end ConditionalPowers.OriginalPositiveNet
