module
public import CommutingLifts.ModularDefectStrips

/-!
# Quantitative balance of the letters that must stay in place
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


theorem lock_after (hs : Forced S w) {i : Fin n} (h : Locked S w c a b i) :
    c < i := by
  obtain ⟨e,he,p,hi⟩ := h
  have := p.1
  have := (hs e he).1
  omega

theorem locked_sum (hs : Forced S w) (hne : a ≠ b) (c : Fin n) (g : Fin m → ℕ) :
    (∑ i : Fin n, if Locked S w c a b i then g (w i) else 0) =
    ∑ _e ∈ S.filter (Pair w c a b), (g b + g a) := by
  let T := S.filter (Pair w c a b)
  have split : univ.filter (Locked S w c a b) = T.image Prod.fst ∪ T.image Prod.snd := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_image,T,Locked]
    grind
  have disj : Disjoint (T.image Prod.fst) (T.image Prod.snd) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,e⟩ := mem_image.mp hy
    have ep := (mem_filter.mp hp).2.2.1
    have eq := (mem_filter.mp hq).2.2.2
    rw [e,ep] at eq
    exact hne eq.symm
  have left : Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) := by
    intro x hx y hy h
    have := (hs x (mem_filter.mp hx).1).1
    have := (hs y (mem_filter.mp hy).1).1
    exact Prod.ext h (by omega)
  have right : Set.InjOn Prod.snd (T : Set (Fin n × Fin n)) := by
    intro x hx y hy h
    have := (hs x (mem_filter.mp hx).1).1
    have := (hs y (mem_filter.mp hy).1).1
    exact Prod.ext (by omega) h
  rw [← sum_filter,split,sum_union disj,sum_image left,sum_image right,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have e := (mem_filter.mp hp).2
  rw [e.2.1,e.2.2]

def number (S : Finset (Fin n × Fin n)) (w : Fin n → Fin m)
    (c : Fin n) (a b i : Fin m) :=
  ∑ x : Fin n, if Locked S w c a b x then (if w x = i then 1 else 0) else 0

theorem numbers (hs : Forced S w) (hne : a ≠ b) (c : Fin n) (i : Fin m) :
    number S w c a b i = number S w c a b (swap a b i) := by
  rw [number,number,
    locked_sum hs hne c (fun j => if j = i then 1 else 0),
    locked_sum hs hne c (fun j => if j = swap a b i then 1 else 0)]
  apply sum_congr rfl
  intro e _
  rw [swap_apply_def]
  split_ifs <;> grind

theorem reflect_count (hs : Forced S w) (hne : a ≠ b) (c : Fin n) (i : Fin m) :
    freq (reflect S w c a b) i + removed w (c.val+1) (swap a b i) =
    freq w (swap a b i) + removed w (c.val+1) i := by
  apply Nat.add_right_cancel (m := number S w c a b (swap a b i))
  conv_rhs => rw [← numbers hs hne c i]
  unfold freq removed number
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ≤ c
  · have he : ¬Locked S w c a b x := fun g => (lock_after hs g).not_ge hx
    have : x.val < c.val+1 := by omega
    rw [stay (Or.inl hx)]
    simp [he,this,add_comm]
    split_ifs <;> rfl
  have : ¬x.val < c.val+1 := by omega
  by_cases hl : Locked S w c a b x
  · rw [stay (Or.inr hl)]
    simp [this,hl,add_comm]
    split_ifs <;> rfl
  have e : swap a b (w x) = i ↔ w x = swap a b i :=
    (swap a b).eq_symm_apply.symm
  simp [reflect,hx,hl,this,e]

end Tableau

end ModularDefect

end
end CommutingLifts
