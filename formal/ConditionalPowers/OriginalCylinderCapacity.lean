import ConditionalPowers.OriginalDyadicOpen
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology
open scoped ENNReal BigOperators
namespace ConditionalPowers.OriginalCylinderCapacity
open OriginalFrostmanFront OriginalSymbolicCylinders OriginalDyadicNet OriginalOpenCapacity
variable {A:Type*} [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A]
local instance :MetricSpace (ℕ→A):=TopologicalSpace.metrizableSpaceMetric (ℕ→A)
def reg (q:ℝ) (S:Set (ℕ→A)):ℝ:=outer (fun U=>cost cyl q U []) S
omit [Nonempty A] in
theorem nonneg {q:ℝ} (qp:0≤q) (S:Set (ℕ→A)):0≤reg q S:=le_ciInf fun U=>(cost_bounds cyl qp U.val []).1
omit [Nonempty A] in
theorem monot {q:ℝ} (qp:0≤q):Monotone (reg (A:=A) q):=mono _ (fun U=>(cost_bounds cyl qp U []).1)
omit [TopologicalSpace A] [DiscreteTopology A] in
theorem zero_if {q:ℝ} (qp:0≤q) {U:Set (ℕ→A)} (w:List A) (dis:Disjoint U (cyl w)):cost cyl q U w=0:=by
  have eq (n:ℕ) (w:List A) (h:Disjoint U (cyl w)):depth cyl q U w n=0:=by
    induction n generalizing w with
    | zero=>
      have fail:¬cyl w⊆U:=by intro yes;obtain ⟨x,hx⟩:=exists_mem w;exact Set.disjoint_left.mp h (yes hx) hx
      simp [depth,fail]
    | succ n ih=>simp [depth,ih _ (h.mono_right (nest _ _))]
  exact le_antisymm (ciSup_le fun n=>(eq n w dis).le) (cost_bounds cyl qp U w).1
theorem empty {q:ℝ} (qp:0≤q):reg q (∅:Set (ℕ→A))=0:=by
  apply le_antisymm _ (nonneg qp _)
  exact (le_open _ (fun U=>(cost_bounds cyl qp U []).1) isOpen_empty (Subset.rfl)).trans_eq (zero_if qp [] (empty_disjoint _))
theorem union {q:ℝ} (qp:0≤q) (br:1≤q*Fintype.card A) (S T:Set (ℕ→A)):reg q (S∪T)≤reg q S+reg q T:=by
  by_contra! lt
  let e:ℝ:=(reg q (S∪T)-(reg q S+reg q T))/3
  have ep:0<e:=by dsimp [e];linarith
  obtain ⟨U,hu⟩:=approx (fun U=>cost cyl q U []) S ep
  obtain ⟨V,hv⟩:=approx (fun U=>cost cyl q U []) T ep
  have h:=OriginalDyadicSubmodular.ssa qp br U.property.1 V.property.1 []
  have bd:reg q (S∪T)≤cost cyl q (U.val∪V.val) []:=le_open _ (fun _=>(cost_bounds cyl qp _ []).1)
    (U.property.1.union V.property.1) (union_subset_union U.property.2 V.property.2)
  change cost cyl q U.val []<reg q S+e at hu;change cost cyl q V.val []<reg q T+e at hv
  dsimp [e] at hu hv;linarith [(cost_bounds cyl qp (U.val∩V.val) []).1]
theorem finite {q:ℝ} (qp:0≤q) (br:1≤q*Fintype.card A) {ι:Type*} (F:Finset ι) (S:ι→Set (ℕ→A)):
    reg q (⋃ j∈F,S j)≤∑ j∈F,reg q (S j):=by
  classical
  induction F using Finset.induction_on with
  | empty=>simp [empty qp]
  | insert i F ni ih=>rw [Finset.sum_insert ni,Finset.set_biUnion_insert];exact (union qp br _ _).trans (add_le_add le_rfl ih)
omit [TopologicalSpace A] [DiscreteTopology A] in
theorem step {q:ℝ} (qp:0≤q) (br:1≤q*Fintype.card A) (U:Set (ℕ→A)) (w:List A) (a:A) (inc:U⊆cyl (a::w)):
    cost cyl q U w≤q*cost cyl q U (a::w):=by
  classical
  have oth (b:A) (h:b≠a):cost cyl q U (b::w)=0:=by
    apply zero_if qp;apply Set.disjoint_left.mpr;intro x hx he
    exact h (he.2.symm.trans (inc hx).2)
  rw [recurrence cyl nest qp br U w,Finset.sum_eq_single a (fun b _ ne=>oth b ne) (by simp)]
  exact min_le_right ..
omit [TopologicalSpace A] [DiscreteTopology A] in
theorem chain {q:ℝ} (qp:0≤q) (br:1≤q*Fintype.card A) (U:Set (ℕ→A)) (w:List A) (inc:U⊆cyl w):
    cost cyl q U []≤q^w.length*cost cyl q U w:=by
  induction w with
  | nil=>simp
  | cons a w ih=>
    exact (ih (inc.trans (nest a w))).trans (by simpa [pow_succ,mul_assoc] using mul_le_mul_of_nonneg_left (step qp br U w a inc) (pow_nonneg qp w.length))
theorem cylinder {q:ℝ} (qp:0≤q) (br:1≤q*Fintype.card A) (w:List A):reg q (cyl w)≤q^w.length:=by
  refine (le_open _ (fun U=>(cost_bounds cyl qp U []).1) (clopen w).isOpen Subset.rfl).trans ((chain qp br (cyl w) w Subset.rfl).trans ?_)
  exact mul_le_of_le_one_right (pow_nonneg qp _) (cost_bounds cyl qp (cyl w) w).2
#print axioms finite
#print axioms cylinder
end ConditionalPowers.OriginalCylinderCapacity
