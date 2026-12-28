module
public import CommutingLifts.CommonGraphsCuts

/-!
# Local cancellation at the last two vertices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

/-- Interval property before the partition is chosen. -/
def Interval {n : ℕ} (A : Attacks n) : Prop :=
  ∀ ⦃i j k⦄, i < j → j < k → A i k = true → A i j = true ∧ A j k = true

namespace Cuts
variable {n : ℕ} (A : Attacks n) (c : Labels n)

/-- The contribution of one possible edge, after taking the partition. -/
def fee (i j : Fin n) : ℕ :=
  if i < j ∧ c i = c j ∧ A i j = true then 1 else 0

def out (i : Fin n) := ∑ j, fee A c i j

theorem fee_zero {i j : Fin n} (h : j ≤ i) : fee A c i j = 0 :=
  ite_eq_right (fun e => (not_lt_of_ge h) e.1)

theorem score (S : Finset (Fin n)) :
    (graph A S).score c = ∑ i ∈ S, ∑ j, if j ∈ S then 0 else fee A c i j := by
  simp only [graph,Multi.score,zero_add,internal]
  conv_rhs => rw [← univ_inter S,← filter_mem_eq_inter, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hs : i ∈ S
  case neg => simp [hs]
  rw [ite_eq_left hs]
  refine sum_congr rfl fun j _ => ?_
  simp only [mem_filter,mem_univ,true_and]
  unfold fee
  split_ifs <;> simp_all

theorem singleton (i : Fin n) : (graph A {i}).score c = out A c i := by
  rw [score,sum_singleton,out]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp [fee_zero]
  simp [h]

theorem double {i j : Fin n} (h : i < j) :
    (graph A {i,j}).score c + fee A c i j = out A c i + out A c j := by
  rw [score,sum_pair h.ne,add_right_comm]
  congr 1
  · rw [show fee A c i j = ∑ v, if v = j then fee A c i v else 0 by simp,
      ← sum_add_distrib,out]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v = j
    · subst v; simp
    by_cases hi : v = i
    · subst v; simp [h.ne,fee_zero]
    simp [hv,hi]
  unfold out
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : v = j
  · subst v; simp [fee_zero]
  by_cases hi : v = i
  · subst v; simp [fee_zero A c h.le]
  simp [hv,hi]

def clipped (i b z : Fin n) : Multi n :=
  ⟨0,fun u v => if u = i ∧ v = z then 0 else (graph A {i,b}).edge u v⟩

theorem restore {i b z : Fin n} (hi : i < b) (hb : b < z) :
    (clipped A i b z).score c + fee A c i z = (graph A {i,b}).score c := by
  rw [show fee A c i z = ∑ u, ∑ v, if u = i ∧ v = z then fee A c u v else 0 by
    simp [ite_and]]
  simp only [Multi.score,clipped,graph,zero_add]
  rw [internal,internal,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases he : u = i ∧ v = z
  · obtain ⟨rfl,rfl⟩ := he
    have hz := hi.trans hb
    simp [fee,hz,hz.ne',hb.ne',ite_and]
  simp [he]

theorem close_fee (ha : Interval A) {i b z : Fin n} (hi : i < b) (hb : b < z)
    (he : fee A c i z ≠ 0) : fee A c i b = fee A c b z := by
  have hh : c i = c z ∧ A i z = true := by
    unfold fee at he
    split at he
    · exact ‹i < z ∧ _›.2
    contradiction
  have H := ha hi hb hh.2
  simp [fee,hi,hb,H,hh.1,eq_comm]

end Cuts

end CommonGraphs

end
end CommutingLifts
