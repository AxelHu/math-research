module
public import CommutingLifts.CumulantsMove

/-!
# Sign-reversing cancellation of all offending tables
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

namespace Pick
variable {A : Board a τ} {j i u : Fin n} (p : Pick A j i u)

include p

theorem reverse : Pick p.flip j u i := by
  have en := p.ne
  constructor
  · change 0 < move A j i u u j
    simp [move,tick]
  · change j < (A.1 * swap i u) u
    simpa using p.high
  · change ((A.1 * swap i u) i).val + 1 = ((A.1 * swap i u) u).val
    simpa using p.prev
  · intro b r hb hr
    change 0 < move A j i u r b at hr
    simp [move,tick,hb.ne] at hr
    have he := p.first b r hb hr
    have hi : r ≠ i := fun e => p.high.not_ge (le_trans (e ▸ he) hb.le)
    have hu : r ≠ u := fun e => hb.not_ge (le_trans p.lower (e ▸ he))
    change (A.1 * swap i u) r ≤ b
    rwa [Perm.mul_apply,swap_apply_of_ne_of_ne hi hu]
  · intro r hr
    change (A.1 * swap i u) r ≤ (A.1 * swap i u) u
    rw [Perm.mul_apply,Perm.mul_apply,swap_apply_right]
    by_cases hi : r = i
    · subst r
      rw [swap_apply_left]
      have := p.prev
      omega
    by_cases hu : r = u
    · subst r
      rw [swap_apply_right]
    rw [swap_apply_of_ne_of_ne hi hu]
    change 0 < move A j i u r j at hr
    exact p.last r (by simpa [move,tick,hi,hu] using hr)

theorem twice : p.reverse.flip = A := by
  refine board_ext ?_ ?_
  · change A.1 * swap i u * swap u i = A.1
    rw [mul_assoc,swap_comm u i,swap_mul_self,mul_one]
  · intro r b
    have h := p.reverse.balance r b
    have g := p.balance r b
    change p.reverse.flip.2.cell r b + _ = p.flip.2.cell r b + _ at h
    change p.flip.2.cell r b + _ = _ at g
    rw [g] at h
    exact Nat.add_right_cancel h

end Pick

variable (a τ)

theorem bad_zero :
    (∑ A : Board a τ with Bad A, sign A.1) = 0 := by
  let S := univ.filter (Bad (a := a) (τ := τ))
  have h (A) (ha : A ∈ S) := pick A (mem_filter.mp ha).2
  choose j i u p using h
  let f (A) (ha : A ∈ S) := (p A ha).flip
  have hf (A) (ha : A ∈ S) : f A ha ∈ S :=
    mem_filter.mpr ⟨mem_univ _,(p A ha).reverse.bad⟩
  refine sum_involution f (fun A ha => ?_) (fun A ha hn => ?_) hf ?_
  · exact (congrArg (sign A.1 + ·) (p A ha).sign_flip).trans (add_neg_cancel _)
  · intro e
    have hneg : sign (f A ha).1 = -sign A.1 := (p A ha).sign_flip
    rw [e] at hneg
    omega
  · intro A ha
    let q := p A ha
    have key {b r v} (k : Pick q.flip b r v) : k.flip = A := by
      obtain ⟨rfl,rfl,rfl⟩ := q.reverse.unique k
      exact q.twice
    exact key (p _ (hf _ ha))

end Alternant

end Cumulants

end
end CommutingLifts
