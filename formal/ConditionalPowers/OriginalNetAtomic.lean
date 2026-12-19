import ConditionalPowers.OriginalCylinderCapacity
import ConditionalPowers.OriginalDecodedWindow
import ConditionalPowers.OriginalDyadicRootContent
import ConditionalPowers.OriginalEuclideanFrostman
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal BigOperators
namespace ConditionalPowers.OriginalNetAtomic
open OriginalFrostmanDyadic OriginalSymbolicCylinders OriginalFrostmanFront OriginalDyadicDecode
open OriginalDyadicRootContent OriginalCylinderCapacity OriginalFrostmanFlow TubeGridLabels
local instance {b:ℕ}:MetricSpace (ℕ→Bits b):=TopologicalSpace.metrizableSpaceMetric (ℕ→Bits b)
theorem cut {A:Type*} [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A] {q:ℝ} (qp:0≤q) (br:1≤q*Fintype.card A)
    (K:Set (ℕ→A)) (w:List A):reg q (K∩cyl w)≤∑ a:A,reg q (K∩cyl (a::w)):=by
  classical
  have sub:K∩cyl w⊆⋃ a:A,K∩cyl (a::w):=fun x h=>mem_iUnion.mpr ⟨x w.length,h.1,h.2,rfl⟩
  exact (monot qp sub).trans (by simpa using finite qp br Finset.univ (fun a:A=>K∩cyl (a::w)))
theorem mesh {b:ℕ} (R:ℝ) (pos:0<R) (i:Index b) (K:Set (ℕ→Bits b)) {q:ℝ} (qp:0≤q) (br:1≤q*Fintype.card (Bits b)) (live:0<reg q K):
    ∃ (D:ℝ≥0∞) (μ:ℕ→ProbabilityMeasure K),D≠⊤ ∧ ∀ (z:E b) (k n:ℕ),
      (μ (k+n):Measure K) ((fun x:K=>decode i R x.val) ⁻¹' ball z (side R k))≤D*ENNReal.ofReal (q^k):=by
  classical
  let v:=fun w:List (Bits b)=>reg q (K∩cyl w)
  have vp (w):0≤v w:=nonneg qp _
  have cut':∀ w,v w≤∑ a:Bits b,v (a::w):=cut qp br K
  have pos':0<v []:=by simpa [v,cyl] using live
  have nonempty (w) (nz:v w≠0):(K∩cyl w).Nonempty:=by
    by_contra! nil;apply nz;change reg q (K∩cyl w)=0;rw [nil,empty qp]
  have c0:=nonempty [] pos'.ne'
  let base:K:=⟨c0.choose,c0.choose_spec.1⟩
  let pick:List (Bits b)→K:=fun w=>if h:v w≠0 then ⟨(nonempty w h).choose,(nonempty w h).choose_spec.1⟩ else base
  let S:=fun w:List (Bits b)=>(Subtype.val:K→(ℕ→Bits b)) ⁻¹' cyl w
  have ok (w) (h:v w≠0):pick w∈S w:=by simpa [pick,S,h] using (nonempty w h).choose_spec.2
  have nested (a) (w):S (a::w)⊆S w:=preimage_mono (nest a w)
  let Z:ℝ≥0∞:=ENNReal.ofReal (v [])
  have z0:Z≠0:=(ENNReal.ofReal_pos.mpr pos').ne'
  let μ:ℕ→ProbabilityMeasure K:=fun n=>⟨Z⁻¹ • atoms v pick [] n,⟨by
    rw [Measure.smul_apply,total v vp cut'];change Z⁻¹*Z=1;exact ENNReal.inv_mul_cancel z0 ENNReal.ofReal_ne_top⟩⟩
  refine ⟨Z⁻¹*((5^b:ℕ):ℝ≥0∞),μ,ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr z0) (by finiteness),?_⟩
  intro z k n;obtain ⟨J,card,miss⟩:=OriginalDecodedWindow.grid i pos z k
  have cap (j:Words (Bits b) k):v (label k j [])≤q^k:=by
    exact (monot qp inter_subset_right).trans (by simpa [len] using cylinder qp br (label k j []))
  have meas:MeasurableSet ((fun x:K=>decode i R x.val) ⁻¹' ball z (side R k)):=
    ((OriginalDyadicDecode.continuous i R).comp continuous_subtype_val).measurable measurableSet_ball
  have bd:=OriginalFrostmanFront.ball v vp cut' S nested pick ok k n [] _ meas J (ENNReal.ofReal (q^k))
    (fun j ne=>Set.disjoint_left.mpr (fun _ hx hy=>Set.disjoint_left.mp (miss j ne) hx hy)) (fun j _=>ENNReal.ofReal_le_ofReal (cap j))
  have jc:(J.card:ℝ≥0∞)≤((5^b:ℕ):ℝ≥0∞):=by exact_mod_cast card
  have le:(J.card:ℝ≥0∞)*ENNReal.ofReal (q^k)≤((5^b:ℕ):ℝ≥0∞)*ENNReal.ofReal (q^k):=by gcongr
  change (Z⁻¹ • atoms v pick [] (k+n)) _≤_;rw [Measure.smul_apply,smul_eq_mul,mul_assoc]
  gcongr;exact bd.trans le
#print axioms mesh
end ConditionalPowers.OriginalNetAtomic
