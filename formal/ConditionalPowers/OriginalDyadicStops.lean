import ConditionalPowers.OriginalDyadicOpen
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology
open scoped ENNReal BigOperators
namespace ConditionalPowers.OriginalDyadicStops
attribute [local instance] Classical.propDecidable
open OriginalDyadicNet OriginalSymbolicCylinders OriginalFrostmanFront
variable {A:Type*} [Fintype A]
def hit (sat:List A→Prop) (w:List A):(n:ℕ)→Words A n→Prop
  | 0,_=>sat w
  | n+1,j=>¬sat w ∧ hit sat (j.1::w) n j.2
def charge (sat:List A→Prop) (q:ℝ) (w:List A) (n:ℕ):ℝ:=by classical exact ∑ j:Words A n,if hit sat w n j then q^n else 0
theorem zero (sat:List A→Prop) (q:ℝ) (w:List A):charge sat q w 0=if sat w then 1 else 0:=by classical simp [charge,hit,Words]
theorem succ (sat:List A→Prop) (q:ℝ) (w:List A) (n:ℕ):charge sat q w (n+1)=if sat w then 0 else q*∑ a:A,charge sat q (a::w) n:=by
  classical
  change (∑ j:A×Words A n,if hit sat w (n+1) j then q^(n+1) else 0)=_
  rw [Fintype.sum_prod_type];simp only [hit];by_cases h:sat w
  · simp [h]
  · simp only [h,not_false_eq_true,true_and,if_false,charge,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro j _;split_ifs <;> ring
theorem budget (m:List A→ℝ) (q:ℝ) (qp:0≤q) (pos:∀ w,0≤m w) (eq:∀ w,m w=min 1 (q*∑ a:A,m (a::w))) (w:List A) (N:ℕ):
    (∑ n∈Finset.range N,charge (fun w=>m w=1) q w n)≤m w:=by
  classical
  induction N generalizing w with
  | zero=>simpa using pos w
  | succ N ih=>
    rw [Finset.sum_range_succ',zero];by_cases h:m w=1
    · simp [succ,h]
    · simp only [succ,h,if_false,add_zero,←Finset.mul_sum]
      rw [Finset.sum_comm];have e:=eq w
      have not:¬1≤q*∑ a:A,m (a::w):=fun ge=>h (e.trans (min_eq_left ge))
      rw [min_eq_right (le_of_not_ge not)] at e
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _=>ih (a::w)) qp).trans_eq e.symm
theorem total (m:List A→ℝ) (q:ℝ) (qp:0≤q) (pos:∀ w,0≤m w) (eq:∀ w,m w=min 1 (q*∑ a:A,m (a::w))) (w:List A):
    (∑' n:ℕ,ENNReal.ofReal (charge (fun w=>m w=1) q w n))≤ENNReal.ofReal (m w):=by
  classical
  apply ENNReal.tsum_le_of_sum_range_le;intro N
  rw [←ENNReal.ofReal_sum_of_nonneg (fun n _=>?_)]
  · exact ENNReal.ofReal_le_ofReal (budget m q qp pos eq w N)
  · exact Finset.sum_nonneg fun _ _=>ite_nonneg (pow_nonneg qp _) le_rfl
omit [Fintype A] in
/-- If a true coded path reaches a saturated cell, the first such cell is represented in the charged countable family. -/
theorem first (sat:List A→Prop) (x:ℕ→A) (w:List A) (start:x∈cyl w) (n:ℕ) (stop:sat (pref x (w.length+n))):
    ∃ (k:ℕ) (j:Words A k),hit sat w k j ∧ x∈cyl (label k j w):=by
  classical
  induction n generalizing w with
  | zero=>
    have s:sat w:=by simpa only [Nat.add_zero,(member _ _).mp start] using stop
    exact ⟨0,PUnit.unit,s,start⟩
  | succ n ih=>
    by_cases h:sat w
    · exact ⟨0,PUnit.unit,h,start⟩
    · let a:=x w.length
      have next:x∈cyl (a::w):=⟨start,rfl⟩
      obtain ⟨k,j,s,hx⟩:=ih (a::w) next (by simpa only [List.length_cons,show w.length+1+n=w.length+(n+1) by omega] using stop)
      exact ⟨k+1,(a,j),⟨h,s⟩,hx⟩
#print axioms total
#print axioms first
end ConditionalPowers.OriginalDyadicStops
