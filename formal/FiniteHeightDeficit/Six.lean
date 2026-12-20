import FiniteHeightDeficit.Windows
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-!
All six ratios in their open windows cannot be covered by any two
positive levels on one axis and three on the other. We allow arbitrary
repetitions in both candidate level functions.
-/

noncomputable section
namespace FiniteHeightDeficit.Six

theorem no_two_by_three (r : Fin 6 → ℝ) (hr : inWindows r)
    (A : Fin 2 → ℝ) (B : Fin 3 → ℝ) (ha : ∀ i, 0 < A i) (hb : ∀ j, 0 < B j) :
    ¬ ∀ i, ∃ s t, r i = A s / B t := by
  intro h
  have hm : ∀ i, ∃ p : Fin 2 × Fin 3, r i = A p.1 / B p.2 := by
    intro i
    obtain ⟨s,t,he⟩ := h i
    exact ⟨(s,t),he⟩
  choose f hf using hm
  have hinj : Function.Injective f := by
    intro i j hij
    apply hr.mono.injective
    rw [hf,hf,hij]
  have hbij := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by simp [Fintype.card_prod]⟩
  let e := Equiv.ofBijective f hbij
  have he (s : Fin 2) (t : Fin 3) : r (e.symm (s,t)) = A s / B t := by
    rw [hf]
    have hh : f (e.symm (s,t)) = (s,t) := e.apply_symm_apply _
    rw [hh]
  have hne : A 0 ≠ A 1 := by
    intro hsame
    have hzero : r (e.symm (0,0)) = r (e.symm (1,0)) := by rw [he,he,hsame]
    have heq := e.symm.injective (hr.mono.injective hzero)
    exact (by decide : (0,0) ≠ ((1,0) : Fin 2 × Fin 3)) heq
  obtain ⟨u,v,huv⟩ : ∃ u v, A u < A v := by
    rcases hne.lt_or_gt with h'|h'
    · exact ⟨0,1,h'⟩
    · exact ⟨1,0,h'⟩
  have hlt (j : Fin 3) : e.symm (u,j) < e.symm (v,j) := by
    apply hr.mono.lt_iff_lt.mp
    rw [he,he]
    exact div_lt_div_of_pos_right huv (hb j)
  choose index hindex using fun j => covers _ _ (hlt j)
  have hi : Function.Injective index := by
    intro i j hij
    have hs := congrArg Prod.fst ((hindex i).symm.trans
      ((congrArg slot hij).trans (hindex j)))
    exact congrArg Prod.snd (e.symm.injective hs)
  refine no_three hr index hi (A v / A u) ?_
  intro j
  rw [quotient,hindex]
  change r (e.symm (v,j)) / r (e.symm (u,j)) = A v / A u
  rw [he, he]
  have hu := ha u
  have hj := hb j
  field_simp

end FiniteHeightDeficit.Six
