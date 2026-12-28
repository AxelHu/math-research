module
public import CommutingLifts.CumulantsVandermonde
public import CommutingLifts.CumulantsOrthogonal

/-!
# Subtracting the staircase from a strictly decreasing exponent
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

open MvPolynomial
variable {R : Type*} [CommRing R]

def reduce (r : Fin n →₀ ℕ) (i : Fin n) := r i - deltaVec i

theorem shifted_strict (ha : Antitone a) : StrictAnti (shifted a) := by
  intro i j h
  simp only [shifted,exponent,deltaVec]
  have := ha h.le
  omega

theorem reduce_shift (a : Fin n → ℕ) : reduce (shifted a) = a := by
  funext i
  simp only [reduce,shifted,exponent,Nat.add_sub_cancel]

theorem dominates {r : Fin n →₀ ℕ} (hr : StrictAnti r) (i : Fin n) :
    deltaVec i ≤ r i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.reverseInduction with
    | last => simp [deltaVec]
    | cast i ih =>
      have h := Fin.strictAnti_iff_succ_lt.mp hr i
      simp only [deltaVec,Fin.val_succ,Fin.val_castSucc] at *
      omega

theorem shift_reduce {r : Fin n →₀ ℕ} (hr : StrictAnti r) : shifted (reduce r) = r := by
  ext i
  rw [shifted,exponent,reduce,Nat.sub_add_cancel (dominates hr i)]

theorem reduce_partition {r : Fin n →₀ ℕ} (hr : StrictAnti r) : Antitone (reduce r) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have h := Fin.strictAnti_iff_succ_lt.mp hr i
    simp only [reduce,deltaVec,Fin.val_succ,Fin.val_castSucc]
    omega

theorem increasing_id (σ : Perm (Fin n)) (h : StrictMono σ) : σ = 1 := by
  apply Equiv.ext
  intro i
  change σ i = i
  induction i using (wellFounded_lt (α := Fin n)).induction with
  | h i ih =>
    have hi : i ≤ σ i := after_prefix le_rfl ih
    let j := σ.symm i
    have hj : σ j = i := σ.apply_symm_apply _
    have he : i ≤ j := le_of_not_gt fun l => l.ne ((ih j l).symm.trans hj)
    exact le_antisymm ((h.monotone he).trans_eq hj) hi

theorem match_shift {b : Fin n → ℕ} (ha : Antitone a) (hb : Antitone b)
    (e : shifted a = expVec ((shifted b) ∘ σ)) : σ = 1 ∧ a = b := by
  have he : ∀ i, shifted a i = shifted b (σ i) := fun i =>
    (DFunLike.congr_fun e i).trans (exponent _ _)
  have hs : StrictMono σ := by
    intro i j h
    have hi := shifted_strict ha h
    rw [he,he] at hi
    exact lt_of_not_ge fun h' => hi.not_ge ((shifted_strict hb).antitone h')
  have ht := increasing_id σ hs
  subst σ
  exact ⟨rfl,(reduce_shift a).symm.trans ((congrArg reduce (show shifted a = shifted b
    from Finsupp.ext he)).trans (reduce_shift b))⟩

end Alternant

end Cumulants

end
end CommutingLifts
