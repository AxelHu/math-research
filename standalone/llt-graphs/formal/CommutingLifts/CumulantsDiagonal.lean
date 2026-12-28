module
public import CommutingLifts.CumulantsInvolution

/-!
# The surviving table is diagonal, including zero parts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable (A : Board a τ)

def Done (j : Fin n) : Prop :=
  A.1 j = j ∧ τ j = j ∧ ∀ b, A.2.cell j b = if j = b then a j else 0

theorem after_prefix {ρ : Perm (Fin n)} {i j : Fin n} (hi : j ≤ i)
    (hp : ∀ b, b < j → ρ b = b) : j ≤ ρ i := by
  by_contra! he
  exact hi.not_gt ((ρ.injective (hp _ he)) ▸ he : i < j)

theorem done_step (ha : Antitone a) (hg : ¬Bad A) (j : Fin n)
    (ih : ∀ b, b < j → Done A b) : Done A j := by
  let i := A.1.symm j
  have hij : A.1 i = j := A.1.apply_symm_apply j
  have hi : j ≤ i := by
    by_contra! hl
    exact hl.ne (((ih i hl).1.symm).trans hij)
  have hj : j ≤ τ j := after_prefix le_rfl (fun b h => (ih b h).2.1)
  have hc : (∑ r, A.2.cell r j) = A.2.cell i j := by
    apply sum_eq_single_of_mem _ (mem_univ _)
    intro b _ hb
    by_contra! hn
    have hle := le_of_not_gt fun he => hg ⟨j,b,Nat.pos_of_ne_zero hn,he⟩
    have he : A.1 b < j :=
      lt_of_le_of_ne hle (fun hh => hb (A.1.injective (hh.trans hij.symm)))
    have hb' : b = A.1 b := A.1.injective (ih _ he).1.symm
    have hlt : b < j := hb'.trans_lt he
    exact hn (((ih b hlt).2.2 j).trans (ite_eq_right hlt.ne))
  have hu := A.2.col j
  rw [hc] at hu
  have hv := A.2.row i
  rw [hij] at hv
  have hlow := A.2.bound i j
  have hmon := ha hi
  have he : i = j := Fin.ext (by omega)
  have ht : τ j = j := Fin.ext (by omega)
  have hm : A.2.cell i j = a j := by omega
  have hs : ∑ b, A.2.cell i b = A.2.cell i j := by omega
  rw [he] at hij hm hs
  refine ⟨hij,ht,fun b => ?_⟩
  by_cases hb : j = b
  · subst b
    simpa using hm
  rw [ite_eq_right hb]
  have hsum := sum_erase_add (univ : Finset (Fin n)) (A.2.cell j) (mem_univ j)
  have hbk : b ∈ (univ : Finset (Fin n)).erase j := mem_erase.mpr ⟨Ne.symm hb,mem_univ _⟩
  have hle := single_le_sum (f := A.2.cell j) (fun _ _ => Nat.zero_le _) hbk
  omega

theorem good (ha : Antitone a) (hg : ¬Bad A) (j : Fin n) : Done A j := by
  apply (wellFounded_lt (α := Fin n)).induction j
  exact done_step A ha hg

theorem only_one (ha : Antitone a) (hg : ¬Bad A) : τ = 1 ∧ A.1 = 1 :=
  ⟨Equiv.ext fun j => (good A ha hg j).2.1,Equiv.ext fun j => (good A ha hg j).1⟩

theorem not_bad (a : Fin n → ℕ) : ¬Bad (τ := 1) (a := a) ⟨1,Table.diagonal a⟩ := by
  rintro ⟨j,i,hi,hij⟩
  change j < i at hij
  change 0 < (if i = j then a i else 0) at hi
  rw [ite_eq_right hij.ne'] at hi
  omega

end Alternant

end Cumulants

end
end CommutingLifts
