module
public import CommutingLifts.CollisionsWhole

/-!
# One-piece LLT data already determine the number of boxes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W T : Type u} {C H K L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]
    [LinearOrder T] [Fintype T] [LinearOrder C] [Fintype C] [LinearOrder H] [Fintype H]
    {g : Grid V C T} {h : Grid W H T}

attribute [local instance high] regionEq


variable {s t : ℕ} (D : g.Setting s) (E : h.Setting t)
    (hc : Function.Injective D.c) (hd : Function.Injective E.c)
    (hg : Function.Surjective g.tag) (hh : Function.Surjective h.tag) (x : T → K)


open Alternant Polynomial
variable (p : T → Prop)

omit [Fintype T] [Fintype C] in
theorem exists_word (g : Grid V C T) : ∃ n, ∃ w : g.Region p → Fin n, g.legal w := by
  let N := ∑ i : g.Region p, g.level i.val
  let w (i : g.Region p) : Fin (N+1) :=
    ⟨g.level i.val,Nat.lt_succ_of_le (single_le_sum (f := fun j : g.Region p => g.level j.val)
      (fun _ _ => Nat.zero_le _) (mem_univ i))⟩
  exact ⟨N+1,w,fun i j h => g.canonical.vert i.val j.val h,
    fun i j h => g.canonical.horiz i.val j.val h⟩

theorem present (n : ℕ) (w : g.Region p → Fin n) (hw : g.legal w) :
    (D.llt p n).coeff (expVec (freq w)) ≠ 0 := by
  rw [Grid.Setting.llt,enumerate,MvPolynomial.coeff_sum]
  intro hz
  have ht := congrArg (Polynomial.eval (1 : ℤ)) hz
  rw [Polynomial.eval_finsetSum,Polynomial.eval_zero] at ht
  refine (ne_of_gt (sum_pos' ?_ ?_)) ht
  · intro v _
    rw [MvPolynomial.coeff_monomial,Grid.Setting.term]
    split
    · split <;> simp
    · simp
  · have hu {I : Type u} (k : Fintype I) (i : I) : i ∈ @univ _ k := @mem_univ _ k i
    exact ⟨w,hu _ w,by simp [MvPolynomial.coeff_monomial,Grid.Setting.term,hw]⟩

theorem card_match (he : ∀ n, D.llt p n = E.llt p n) :
    Fintype.card (g.Region p) = Fintype.card (h.Region p) := by
  obtain ⟨n,w,hw⟩ := exists_word p g
  have hv := present D p n w hw
  rw [he] at hv
  by_contra hne
  exact hv (outside E.term (freq w) (by rwa [mass]))

def matching (he : SameSingles D E) : Matching g h :=
  fun i => Fintype.equivOfCardEq (card_match D E (site i) (he i))

end Motion

end Collisions

end
end CommutingLifts
