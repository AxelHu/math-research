module
public import CommutingLifts.BicumulantsWedge

/-!
# Pushforward of the factorial weights along the two restrictions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions ChainWeight
attribute [local instance] ChainWeight.partType

namespace Wedge
variable {h v s : ℕ} (D : Wedge h v s)

theorem above (p : Part s) :
    (∑ q : Part s with p ≤ q, weight q) = if p = ⊤ then 1 else 0 := by
  by_cases he : p = ⊤
  · subst p
    simp [Finset.sum_filter,weight_top]
  · rw [sum_above p he,ite_eq_right he]

def pushed (p : Part h × Part v) := ∑ a : Part s with D.split a = p, weight a

theorem cone (p : Part h × Part v) :
    (∑ q : Part h × Part v with p ≤ q, D.pushed q) =
      ∑ q : Part h × Part v with p ≤ q, weight q.1 * weight q.2 := by
  have lhs : (∑ q : Part h × Part v with p ≤ q, D.pushed q) =
      ∑ a : Part s with D.glue p ≤ a, weight a := by
    unfold pushed
    simp only [Finset.sum_filter _ weight]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro a _
    simp [adjoint]
  have rhs : (∑ q : Part h × Part v with p ≤ q, weight q.1 * weight q.2) =
      (∑ q : Part h with p.1 ≤ q, weight q) * ∑ r : Part v with p.2 ≤ r, weight r := by
    rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_filter,Finset.sum_filter]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [Prod.le_def]
    split_ifs <;> simp <;> tauto
  rw [lhs,rhs,above,above,above,D.glue_top]
  have ht : p = ⊤ ↔ p.1 = ⊤ ∧ p.2 = ⊤ := Prod.ext_iff
  simp only [ht]
  split_ifs <;> simp_all

theorem strict {p q : Part h × Part v} (hg : p < q) :
    blocks q.1 + blocks q.2 < blocks p.1 + blocks p.2 := by
  have aux {k : ℕ} {a b : Part k} (hle : a ≤ b) : blocks b ≤ blocks a := by
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (block_drop _ _ hlt).le
  rcases Prod.lt_iff.mp hg with ⟨a,b⟩ | ⟨a,b⟩
  · exact Nat.add_lt_add_of_lt_of_le (block_drop _ _ a) (aux b)
  · exact Nat.add_lt_add_of_le_of_lt (aux a) (block_drop _ _ b)

theorem product (p : Part h × Part v) :
    D.pushed p = weight p.1 * weight p.2 := by
  have he := D.cone p
  let U := univ.filter (fun q : Part h × Part v => p ≤ q)
  have h : p ∈ U := by simp [U]
  have hs : (∑ q ∈ U.erase p, D.pushed q) =
      ∑ q ∈ U.erase p, weight q.1 * weight q.2 := by
    apply sum_congr rfl
    intro q hq
    have hg := lt_of_le_of_ne (mem_filter.mp (mem_erase.mp hq).2).2
      (Ne.symm (mem_erase.mp hq).1)
    exact product q
  rw [← add_sum_erase _ _ h,← add_sum_erase _ (fun q => weight q.1 * weight q.2) h,hs] at he
  exact add_right_cancel he
termination_by blocks p.1 + blocks p.2
decreasing_by exact strict hg

theorem integrate (f : Part h × Part v → ℤ) :
    (∑ a, weight a * f (D.split a)) =
      ∑ p : Part h, ∑ q : Part v, weight p * weight q * f (p,q) := by
  have he : (∑ p : Part h × Part v, D.pushed p * f p) =
      ∑ p : Part h, ∑ q : Part v, weight p * weight q * f (p,q) := by
    simp_rw [product]
    rw [Fintype.sum_prod_type]
  rw [← he]
  simp only [pushed,Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [ite_mul]

end Wedge

end Bicumulants

end
end CommutingLifts
