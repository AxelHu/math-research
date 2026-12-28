module
public import CommutingLifts.ModularDefectPieri

/-!
# Identification of the survivors with ballot row sequences in the ordinary label order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


def Ballot (lam : Fin m → ℕ) (w : Fin n → Fin m) : Prop :=
  freq w = lam ∧ ∀ t ≤ n, Antitone (removed w t)

def reverse (w : Fin n → Fin m) := w ∘ Fin.revPerm

theorem reverse_at (w : Fin n → Fin m) (i : Fin n) : reverse w i = w i.rev := rfl

theorem reverse_reverse (w : Fin n → Fin m) : reverse (reverse w) = w := by
  funext i
  rw [reverse_at,reverse_at,Fin.rev_rev]

theorem balance (w : Fin n → Fin m) (t : ℕ) (i : Fin m) :
    removed w t i + removed (reverse w) (n-t) i = freq w i := by
  unfold removed freq
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun x : Fin n =>
    if x.val < n-t ∧ reverse w x = i then 1 else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change _ + (if x.rev.val < n-t ∧ reverse w x.rev = i then 1 else 0) = _
  rw [Fin.val_rev,reverse_at,Fin.rev_rev]
  split_ifs <;> omega

theorem std_iff : standard lam w ↔ Ballot lam (reverse w) := by
  have he : freq (reverse w) = freq w := freq_perm w Fin.revPerm
  refine ⟨fun ⟨h,k⟩ => ⟨he.trans h,?_⟩,fun ⟨h,k⟩ => ⟨he.symm.trans h,?_⟩⟩
  · intro t ht i j hij
    obtain hj|rfl := lt_or_eq_of_le hij
    · have g := k (n-t) (by omega) i j hj
      have e (x) := balance w (n-t) x
      simp only [Nat.sub_sub_self ht,h] at e
      have := e i
      have := e j
      omega
    exact le_rfl
  · intro t ht i j hij
    have g := k (n-t) (by omega) hij.le
    have e (x) := balance w t x
    rw [he] at h
    simp only [h] at e
    have := e i
    have := e j
    omega

theorem monotone_count (w : Fin n → Fin m) (i : Fin m) : Monotone (fun t => removed w t i) := by
  intro t u h
  apply sum_le_sum
  intro x _
  split_ifs <;> omega

theorem earlier (w : Fin n → Fin m) {x y : Fin n} (h : x < y) :
    removed w x.val (w x) < removed w y.val (w x) := by
  have e : x.val+1 ≤ y.val := by omega
  have g := monotone_count w (w x) e
  simp only [removed_next,ite_true] at g
  exact g

theorem place_lt (h : Ballot lam w) (x : Fin n) :
    removed w x.val (w x) < lam (w x) := by
  have e := monotone_count w (w x) (show x.val+1 ≤ n by omega)
  simp only [removed_next,ite_true,removed_full,h.1] at e
  exact e

end Tableau

end ModularDefect

end
end CommutingLifts
