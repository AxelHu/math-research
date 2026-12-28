module
public import CommutingLifts.ModularDefectRowFlip

/-!
# Sign cancellation for any prescribed set of adjacent descents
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


abbrev Input (m n : ℕ) := Perm (Fin m) × (Fin n → Fin m)

def terms (lam : Fin m → ℕ) (S : Finset (Fin n × Fin n)) :=
  univ.filter (fun p : Input m n => Fits lam p.1 (freq p.2) ∧ Forced S p.2)

theorem terms_mem {p : Input m n} :
    p ∈ terms lam S ↔ Fits lam p.1 (freq p.2) ∧ Forced S p.2 := by
  simp [terms]

def flip (S : Finset (Fin n × Fin n)) (p : Input m n) (c : Fin n) (a b : Fin m) :
    Input m n := (p.1 * swap a b,reflect S p.2 c a b)

theorem flip_twice {p : Input m n} (hp : p ∈ terms lam S) (h : Fault lam p.2 c a b) :
    flip S (flip S p c a b) c a b = p := by
  unfold flip
  simp only [mul_assoc,swap_mul_self,mul_one,reflect_twice (terms_mem.mp hp).2 h]

theorem flip_mem {p : Input m n} (hp : p ∈ terms lam S) (h : Fault lam p.2 c a b) :
    flip S p c a b ∈ terms lam S := by
  obtain ⟨hw,hs⟩ := terms_mem.mp hp
  exact terms_mem.mpr ⟨shifted_reflection hs h hw,reflected_forced hs h⟩

theorem bad_sum (ha : Antitone lam) (S : Finset (Fin n × Fin n)) :
    (∑ p ∈ terms lam S with ¬Good lam p.2, sign p.1) = 0 := by
  let D := (terms lam S).filter (fun p => ¬Good lam p.2)
  have exists_fault (p) (hp : p ∈ D) := first_fault ha (mem_filter.mp hp).2
  choose c a b h using exists_fault
  let f p (hp : p ∈ D) := flip S p (c p hp) (a p hp) (b p hp)
  have hf (p) (hp : p ∈ D) : f p hp ∈ D :=
    mem_filter.mpr ⟨flip_mem (mem_filter.mp hp).1 (h p hp), ((h p hp).reverse S).bad⟩
  have neg (p) (hp : p ∈ D) : sign (f p hp).1 = -sign p.1 :=
    sign_flip p.1 (by have := (h p hp).next; omega)
  refine sum_involution f (fun p hp => ?_) (fun p hp hn => ?_) hf ?_
  · rw [neg,add_neg_cancel]
  · intro e
    have he := neg p hp
    rw [e] at he
    omega
  · intro p hp
    have ret {z i j} (g : Fault lam (f p hp).2 z i j) :
        flip S (f p hp) z i j = p := by
      obtain ⟨rfl,rfl,rfl⟩ := ((h p hp).reverse S).unique g
      exact flip_twice (mem_filter.mp hp).1 (h p hp)
    exact ret (h _ (hf p hp))

def standard (lam : Fin m → ℕ) (w : Fin n → Fin m) : Prop :=
  freq w = lam ∧ Good lam w

theorem prescribed (ha : Antitone lam) (S : Finset (Fin n × Fin n)) :
    (∑ p ∈ terms lam S, sign p.1) =
      ∑ w : Fin n → Fin m with standard lam w ∧ Forced S w, (1 : ℤ) := by
  rw [← sum_filter_add_sum_filter_not (terms lam S) (fun p => Good lam p.2),bad_sum ha,add_zero]
  refine sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨he,hg⟩ := mem_filter.mp hp
    obtain ⟨hw,hs⟩ := terms_mem.mp he
    rw [survivor hg hw] at hw
    exact mem_filter.mpr ⟨mem_univ _,⟨fits_one.mp hw,hg⟩,hs⟩
  · intro p hp q hq e
    obtain ⟨he,hg⟩ := mem_filter.mp hp
    obtain ⟨hf,hk⟩ := mem_filter.mp hq
    exact Prod.ext ((survivor hg (terms_mem.mp he).1).trans
      (survivor hk (terms_mem.mp hf).1).symm) e
  · intro w hw
    obtain ⟨⟨he,hg⟩,hs⟩ := (mem_filter.mp hw).2
    exact ⟨(1,w),mem_filter.mpr ⟨terms_mem.mpr ⟨fits_one.mpr he,hs⟩,hg⟩,rfl⟩
  · intro p hp
    obtain ⟨he,hg⟩ := mem_filter.mp hp
    rw [survivor hg (terms_mem.mp he).1,sign_one]

end Tableau

end ModularDefect

end
end CommutingLifts
