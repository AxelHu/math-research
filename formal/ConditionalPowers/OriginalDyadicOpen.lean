import ConditionalPowers.OriginalDyadicSubmodular
import ConditionalPowers.OriginalOpenCertificate
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalDyadicOpen
open OriginalDyadicNet OriginalSymbolicCylinders OriginalFrostmanCapacity
variable {A:Type*} [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A]
omit [Nonempty A] in
theorem monotone_union (q:ℝ) (w:List A) (n:ℕ) (U:ℕ→Set (ℕ→A)) (opened:∀ i,IsOpen (U i)) (up:Monotone U):
    ∀ᶠ i:ℕ in atTop,depth cyl q (U i) w n=depth cyl q (⋃ j,U j) w n:=by
  classical
  induction n generalizing w with
  | zero=>
    by_cases yes:cyl w⊆⋃ i,U i
    · obtain ⟨L,cover⟩:=(clopen w).isClosed.isCompact.elim_finite_subcover U opened yes
      let k:=∑ j∈L,j
      filter_upwards [eventually_ge_atTop k] with i hi
      have h:cyl w⊆U i:=by intro x hx;obtain ⟨j,hj,mem⟩:=mem_iUnion₂.mp (cover hx);exact up ((Finset.single_le_sum (f:=id) (fun _ _=>Nat.zero_le _) hj).trans hi) mem
      simp [depth,yes,h]
    · exact Eventually.of_forall fun i=>by have ne:¬cyl w⊆U i:=fun h=>yes (h.trans (subset_iUnion _ i));simp [depth,yes,ne]
  | succ n ih=>
    have e:∀ᶠ i:ℕ in atTop,∀ a:A,depth cyl q (U i) (a::w) n=depth cyl q (⋃ j,U j) (a::w) n:=eventually_all.mpr fun a=>ih (a::w)
    exact e.mono fun i eq=>by simp [depth,eq]
omit [Nonempty A] in
theorem below_open {q:ℝ} (qp:0≤q) (U:ℕ→Set (ℕ→A)) (op:∀ i,IsOpen (U i)) (up:Monotone U) (t:ℝ) (bd:∀ n,cost cyl q (U n) []≤t):cost cyl q (⋃ n,U n) []≤t:=by
  apply ciSup_le;intro n;obtain ⟨i,eq⟩:=(monotone_union q [] n U op up).exists
  rw [←eq];exact (depth_le _ qp _ _ _).trans (bd i)
local instance :MetricSpace (ℕ→A):=TopologicalSpace.metrizableSpaceMetric (ℕ→A)
def net {q:ℝ} (qp:0≤q) (branch:1≤q*Fintype.card A):Capacity (ℕ→A):=
  OriginalOpenCertificate.capacity (fun U=>cost cyl q U []) (fun U=>(cost_bounds cyl qp U []).1)
    (fun _ _ u v=>OriginalDyadicSubmodular.ssa qp branch u v [])
    (fun U op up t bd=>below_open qp U op up t bd)
theorem analytic {q:ℝ} (qp:0≤q) (branch:1≤q*Fintype.card A) {B:Set (ℕ→A)} (an:AnalyticSet B) {t:ℝ≥0∞} (h:t<(net qp branch).mass B):
    ∃ K⊆B,IsCompact K ∧ t≤(net qp branch).mass K:=by
  rw [AnalyticSet] at an;rcases an with rfl|⟨f,cont,rfl⟩
  · exact ⟨∅,Subset.rfl,isCompact_empty,h.le⟩
  · exact OriginalFrostmanCapacity.extract (net qp branch) f cont h
#print axioms analytic
end ConditionalPowers.OriginalDyadicOpen
