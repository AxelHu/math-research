module
public import CommutingLifts.ModularDefectBallot

/-!
# Greedy extension of an arbitrary ballot prefix to a prescribed larger partition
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


theorem removed_mass (w : Fin n → Fin m) {t : ℕ} (ht : t ≤ n) :
    ∑ i, removed w t i = t := by
  induction t with
  | zero => simp [removed_zero]
  | succ t ih =>
    let x : Fin n := ⟨t,ht⟩
    change ∑ i, removed w (x.val+1) i = t+1
    simp_rw [removed_next]
    rw [sum_add_distrib]
    have e : ∑ i, removed w x.val i = t := ih (by omega)
    rw [e]
    simp

structure Prefix (lam : Fin m → ℕ) (w : Fin n → Fin m) (r : ℕ) : Prop where
  good : ∀ t ≤ r, Antitone (removed w t)
  fits : ∀ i, removed w r i ≤ lam i

theorem same_prefix {r t : ℕ} (ht : t ≤ r) (he : ∀ x : Fin n, x.val < r → u x = w x) :
    removed u t = removed w t := by
  funext i
  apply sum_congr rfl
  intro x _
  by_cases hx : x.val < t
  · rw [he x (by omega)]
  simp [hx]

theorem extend_part {r : ℕ} (w : Fin n → Fin m) (hr : r < n)
    (sz : ∑ i, lam i = n) :
    ∃ i, removed w r i < lam i ∧ ∀ j < i, lam j ≤ removed w r j := by
  let D := univ.filter (fun i => removed w r i < lam i)
  have hn : D.Nonempty := by
    by_contra! h
    have hle (i) : lam i ≤ removed w r i := by
      by_contra! hi
      exact (Finset.notMem_empty i) (h ▸ (mem_filter.mpr ⟨mem_univ i,hi⟩ : i ∈ D))
    have he := sum_le_sum (s := univ) fun i _ => hle i
    rw [sz,removed_mass w hr.le] at he
    omega
  refine ⟨D.min' hn,(mem_filter.mp (min'_mem D hn)).2,?_⟩
  intro j hj
  by_contra! g
  exact hj.not_ge (min'_le D j (mem_filter.mpr ⟨mem_univ _,g⟩))

theorem extend_one {r : ℕ} (ha : Antitone lam) (sz : ∑ i, lam i = n)
    (hr : r < n) (h : Prefix lam w r) :
    ∃ u : Fin n → Fin m, Prefix lam u (r+1) ∧ ∀ x, x.val < r → u x = w x := by
  obtain ⟨i,hi,prev⟩ := extend_part w hr sz
  let x : Fin n := ⟨r,hr⟩
  let u := Function.update w x i
  have same (y : Fin n) (hy : y.val < r) : u y = w y := by
    have he : y ≠ x := by have : x.val = r := rfl;omega
    exact Function.update_of_ne he _ _
  have he (j : Fin m) : removed u (r+1) j = removed w r j + if i = j then 1 else 0 := by
    change removed u (x.val+1) j = _
    rw [removed_next,same_prefix (show x.val ≤ r from le_rfl) same]
    simp [u,x]
  refine ⟨u,⟨?_,?_⟩,same⟩
  · intro t ht
    by_cases hs : t ≤ r
    · rw [same_prefix hs same]
      exact h.good t hs
    have ht' : t = r+1 := by omega
    subst t
    intro j k hjk
    rw [he,he]
    have := h.good r le_rfl hjk
    by_cases e : i = k
    · subst k
      rcases lt_or_eq_of_le hjk with q|rfl
      · have := prev j q
        have := ha q.le
        simp only [ite_true]
        omega
      exact le_rfl
    rw [ite_eq_right e]
    omega
  · intro j
    rw [he]
    by_cases e : i = j
    · subst j; simp only [ite_true]; omega
    have := h.fits j
    rw [ite_eq_right e,add_zero]
    exact this

theorem finish (ha : Antitone lam) (sz : ∑ i, lam i = n) {r : ℕ} (hr : r ≤ n)
    (h : Prefix lam w r) :
    ∃ u : Fin n → Fin m, Ballot lam u ∧ ∀ x, x.val < r → u x = w x := by
  have step (k : ℕ) (hle : r ≤ k) (hkn : k ≤ n) :
      ∃ u : Fin n → Fin m, Prefix lam u k ∧ ∀ x, x.val < r → u x = w x := by
    induction k, hle using Nat.le_induction with
    | base => exact ⟨w,h,fun _ _ => rfl⟩
    | succ k hle ih =>
      obtain ⟨v,hv,ev⟩ := ih (by omega)
      obtain ⟨u,hu,eu⟩ := extend_one ha sz hkn hv
      exact ⟨u,hu,fun x hx => (eu x (lt_of_lt_of_le hx hle)).trans (ev x hx)⟩
  obtain ⟨u,hu,eu⟩ := step n hr le_rfl
  refine ⟨u,⟨?_,hu.good⟩,eu⟩
  have he : ∀ i, freq u i ≤ lam i := fun i => by rw [← removed_full];exact hu.fits i
  funext i
  by_contra! hi
  have hlt := sum_lt_sum (s := univ) (fun j _ => he j)
    ⟨i,mem_univ i,lt_of_le_of_ne (he i) hi⟩
  rw [mass,Fintype.card_fin,sz] at hlt
  exact lt_irrefl _ hlt

end Tableau

end ModularDefect

end
end CommutingLifts
