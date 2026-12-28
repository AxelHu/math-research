module

public import CommutingLifts.CumulantsMobiusBlocks

/-!
# The partition-lattice coefficient in the Euler characteristic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace ChainWeight

open Chains Restrictions Finset
open scoped Classical

variable {s : ℕ}

/-- The signed factorial indexed by the number of blocks minus one. -/
def coeff (d : ℕ) : ℤ := (-1 : ℤ)^d * d.factorial

theorem coeff_succ (n : ℕ) :
    coeff (n+1) = -((↑(n+1 : ℕ) : ℤ) * coeff n) := by
  rw [coeff,coeff,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem weight_formula (p : Part s) :
    weight p = coeff (blocks p - 1) := by
  by_cases h : p = ⊤
  · rw [h,weight_top,one_block]
    rfl
  have h₁ := merge_sum p h
  have hn := many_blocks h
  let o := key p none
  have he : (∑ k ∈ univ.erase o, weight (merge p k)) =
      ∑ _k ∈ univ.erase o, coeff (blocks p - 1 - 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk₀ : k ≠ key p none := (mem_erase.mp hk).1
    have hb := block_count hk₀
    rw [weight_formula (merge p k),hb]
  rw [← Finset.add_sum_erase _ _ (mem_univ o),he,Finset.sum_const,
    Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,nsmul_eq_mul] at h₁
  change weight (merge p (key p none)) +
    ↑(blocks p - 1) * coeff (blocks p - 1 - 1) = 0 at h₁
  rw [same_block] at h₁
  have hc := coeff_succ (blocks p - 1 - 1)
  rw [show blocks p - 1 - 1 + 1 = blocks p - 1 by omega] at hc
  exact (eq_neg_of_add_eq_zero_left h₁).trans hc.symm
termination_by blocks p
decreasing_by omega

/-- In particular, the weight is the prescribed Möbius coefficient,
including the one-block case. -/
theorem factorial (p : Part s) :
    weight p = (-1 : ℤ)^(blocks p - 1) * (blocks p - 1).factorial :=
  weight_formula p

attribute [local instance] pathType

variable {M : Type*} [AddCommGroup M]

/-- Reindexing the actual cochain degrees. The degree is one less than
the list length, so the one-element chain contributes with positive sign. -/
theorem fixed_degree (n : ℕ) [Fintype (Cell (Part s) (n+1))] (f : Part s → M) :
    (∑ c : Cell (Part s) (n+1), f (c.val.headD ⊤)) =
    ∑ l : Path s with l.val.length - 1 = n, f (first l) := by
  refine Finset.sum_bij (fun c _ => ⟨c.val, rfl, c.property.2⟩) ?_ ?_ ?_ ?_
  · intro c _
    exact mem_filter.mpr ⟨mem_univ _, by
      change c.val.length - 1 = n
      rw [c.property.1, Nat.add_sub_cancel]⟩
  · intro a _ b _ e
    exact Subtype.ext (congrArg (fun l : Path s => l.val) e)
  · intro l hl
    have he : l.val.length - 1 = n := (mem_filter.mp hl).2
    have := len_pos l
    exact ⟨⟨l.val, by omega, l.property.2⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem by_degree [∀ n, Fintype (Cell (Part s) n)] (f : Part s → M) :
    (∑ n ∈ Finset.range (s+1), (-1 : ℤ)^n •
      ∑ c : Cell (Part s) (n+1), f (c.val.headD ⊤)) =
    ∑ l : Path s, sign l • f (first l) := by
  simp_rw [fixed_degree,Finset.smul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  have he : l.val.length - 1 ∈ Finset.range (s+1) := by
    rw [Finset.mem_range]
    have := chains_end l.property
    omega
  rw [Finset.sum_ite_eq,ite_eq_left he]
  rfl

theorem by_head [Fintype (Part s)] (f : Part s → M) :
    (∑ l : Path s, sign l • f (first l)) = ∑ p : Part s, weight p • f p := by
  symm
  simp_rw [weight,Finset.sum_smul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_ite_eq,ite_eq_left (mem_univ _)]

variable [Fintype (Part s)] [∀ n, Fintype (Cell (Part s) n)]

/-- Euler characteristic in any additive group of coefficients, including
a character ring. There is no additional rank sign on either side here. -/
theorem euler (f : Part s → M) :
    (∑ n ∈ Finset.range (s+1), (-1 : ℤ)^n •
      ∑ c : Cell (Part s) (n+1), f (c.val.headD ⊤)) =
    ∑ p : Part s, ((-1 : ℤ)^(blocks p - 1) * (blocks p - 1).factorial) • f p := by
  rw [by_degree,by_head]
  exact Finset.sum_congr rfl fun p _ => by rw [factorial]

theorem euler_int (f : Part s → ℤ) :
    (∑ n ∈ Finset.range (s+1), (-1 : ℤ)^n *
      ∑ c : Cell (Part s) (n+1), f (c.val.headD ⊤)) =
    ∑ p : Part s, (-1 : ℤ)^(blocks p - 1) * (blocks p - 1).factorial * f p := by
  simpa only [zsmul_eq_mul,Int.cast_id] using euler f

end ChainWeight
end Cumulants

end
end CommutingLifts
