module
public import CommutingLifts.CumulantsDiagonal

/-!
# The full signed contingency evaluation with arbitrary shifted columns
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable (τ)

theorem delta (ha : Antitone a) :
    (∑ A : Board a τ, sign A.1) = if τ = 1 then 1 else 0 := by
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Board a τ)) Bad, bad_zero,zero_add]
  by_cases ht : τ = 1
  · subst τ
    rw [ite_eq_left rfl]
    let D : Board a 1 := ⟨1,Table.diagonal a⟩
    rw [sum_eq_single_of_mem D (mem_filter.mpr ⟨mem_univ _,not_bad _⟩)]
    · exact sign_one
    · intro A hA e
      have hg := (mem_filter.mp hA).2
      exact (e (board_ext (only_one A ha hg).2 (fun i => (good A ha hg i).2.2))).elim
  rw [ite_eq_right ht]
  exact sum_eq_zero fun A hA => (ht (only_one A ha (mem_filter.mp hA).2).1).elim

theorem orthogonal (ha : Antitone a) :
    (∑ σ : Perm (Fin n), sign σ * (Fintype.card (Table a σ τ) : ℤ)) =
      if τ = 1 then 1 else 0 := by
  have h := delta τ ha
  rw [Fintype.sum_sigma] at h
  simpa [mul_comm] using h

def pos (σ : Perm (Fin n)) := sign σ = 1
abbrev neg (σ : Perm (Fin n)) := ¬pos σ

theorem sign_sum {M : Type*} [AddCommGroup M] (f : Perm (Fin n) → M) :
    ∑ σ, sign σ • f σ =
      (∑ σ : {σ : Perm (Fin n) // pos σ}, f σ.val) -
        ∑ σ : {σ : Perm (Fin n) // neg σ}, f σ.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype pos, sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro σ _
    rw [show sign σ.val = 1 from σ.property,one_smul]
  · apply sum_congr rfl
    intro σ _
    have h : sign σ.val = -1 := (sign_cases σ.val).resolve_left σ.property
    rw [h,neg_one_smul]

theorem delta_card (ha : Antitone a) :
    (∑ σ : {σ : Perm (Fin n) // pos σ}, (Fintype.card (Table a σ.val τ) : ℤ)) -
      (∑ σ : {σ : Perm (Fin n) // neg σ}, (Fintype.card (Table a σ.val τ) : ℤ)) =
      if τ = 1 then 1 else 0 := by
  rw [← sign_sum (fun σ => (Fintype.card (Table a σ τ) : ℤ))]
  simp only [smul_eq_mul,orthogonal τ ha]

end Alternant

end Cumulants

end
end CommutingLifts
