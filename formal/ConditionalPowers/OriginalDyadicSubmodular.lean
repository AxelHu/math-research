import ConditionalPowers.OriginalDyadicNet
import ConditionalPowers.OriginalSymbolicCylinders
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology
open scoped BigOperators
namespace ConditionalPowers.OriginalDyadicSubmodular
open OriginalDyadicNet OriginalFrostmanFront OriginalSymbolicCylinders
variable {A X:Type*} [Fintype A]
theorem capped {a b u v:ℝ} (h:a+b≤u+v) (bU:b≤u) (bV:b≤v):
    min 1 a+min 1 b≤min 1 u+min 1 v:=by simp only [min_def];split_ifs <;> linarith
theorem total {u v:ℝ} (h:1≤u+v) (hu:0≤u) (hv:0≤v):1≤min 1 u+min 1 v:=by simp only [min_def];split_ifs <;> linarith
theorem covering (S:List A→Set X) {q:ℝ} (qp:0≤q) (branch:1≤q*Fintype.card A) (U V:Set X) (w:List A) (n:ℕ)
    (h:∀ j:Words A n,S (label n j w)⊆U ∨ S (label n j w)⊆V):
    1≤depth S q U w n+depth S q V w n:=by
  classical
  induction n generalizing w with
  | zero=>
    rcases h PUnit.unit with hu|hv
    · have eq:S w⊆U:=hu;rw [show depth S q U w 0=1 by simp [depth,eq]];linarith [(bounds S qp V w 0).1]
    · have eq:S w⊆V:=hv;rw [show depth S q V w 0=1 by simp [depth,eq]];linarith [(bounds S qp U w 0).1]
  | succ n ih=>
    have each (a:A):1≤depth S q U (a::w) n+depth S q V (a::w) n:=ih _ (fun j=>h (a,j))
    have add:((Fintype.card A:ℕ):ℝ)≤(∑ a:A,depth S q U (a::w) n)+(∑ a:A,depth S q V (a::w) n):=by
      simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.univ) (fun a _=>each a)
    apply total _ (mul_nonneg qp (Finset.sum_nonneg fun _ _=>(bounds S qp U _ n).1)) (mul_nonneg qp (Finset.sum_nonneg fun _ _=>(bounds S qp V _ n).1))
    rw [←mul_add];exact branch.trans (mul_le_mul_of_nonneg_left add qp)
variable [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
/-- Strong subadditivity for the genuine open-prefix capacity. At a full union leaf use a finite clopen subcover, not the false assertion that either original open contains that leaf. -/
theorem ssa {q:ℝ} (qp:0≤q) (branch:1≤q*Fintype.card A) {U V:Set (ℕ→A)} (u:IsOpen U) (v:IsOpen V) (w:List A):
    cost cyl q (U∪V) w+cost cyl q (U∩V) w≤cost cyl q U w+cost cyl q V w:=by
  classical
  have base (w:List A) (cov:cyl w⊆U∪V):1≤cost cyl q U w+cost cyl q V w:=by
    obtain ⟨n,hit⟩:=uniform u v w cov
    exact (covering cyl qp branch _ _ _ n hit).trans (add_le_add (depth_le _ qp _ _ n) (depth_le _ qp _ _ n))
  have full' (W:Set (ℕ→A)) (w:List A) (sub:cyl w⊆W):cost cyl q W w=1:=by
    apply le_antisymm (cost_bounds _ qp _ _).2;rw [←full cyl nest branch w sub 0];exact depth_le _ qp _ _ 0
  have finite (n:ℕ) (w:List A):depth cyl q (U∪V) w n+depth cyl q (U∩V) w n≤cost cyl q U w+cost cyl q V w:=by
    induction n generalizing w with
    | zero=>
      by_cases both:cyl w⊆U∩V
      · have u':=both.trans inter_subset_left;have v':=both.trans inter_subset_right
        rw [full' U w u',full' V w v'];linarith [(bounds cyl qp (U∪V) w 0).2,(bounds cyl qp (U∩V) w 0).2]
      · by_cases un:cyl w⊆U∪V
        · simpa [depth,both,un] using base w un
        · simp [depth,both,un];linarith [(cost_bounds cyl qp U w).1,(cost_bounds cyl qp V w).1]
    | succ n ih=>
      rw [recurrence cyl nest qp branch U w,recurrence cyl nest qp branch V w];apply capped
      · rw [←mul_add,←mul_add,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _=>ih (a::w)) qp
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _=>(setmono cyl qp inter_subset_left (a::w) n).trans (depth_le _ qp U _ n)) qp
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _=>(setmono cyl qp inter_subset_right (a::w) n).trans (depth_le _ qp V _ n)) qp
  exact le_of_tendsto ((tendsto cyl nest qp branch (U∪V) w).add (tendsto cyl nest qp branch (U∩V) w)) (Eventually.of_forall fun n=>finite n w)
#print axioms ssa
end ConditionalPowers.OriginalDyadicSubmodular
