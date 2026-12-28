module
public import CommutingLifts.CommonGraphsSix
public import CommutingLifts.CommonGraphsRename
public import Mathlib.Logic.Equiv.Basic

/-!
# All perfect matchings have the same forbidden degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Six

abbrev Relabelling := Perm (Fin 6)

def align (σ : Relabelling) (i j : Fin 6) : Relabelling :=
  if σ i < σ j then σ else (Equiv.swap i j).trans σ

theorem aligned (σ : Relabelling) {i j : Fin 6} (h : i ≠ j) :
    align σ i j i < align σ i j j := by
  unfold align
  split
  · assumption
  rename_i hn
  simpa using (lt_of_le_of_ne (le_of_not_gt hn) (σ.injective.ne h.symm))

theorem unaffected (σ : Relabelling) {i j k : Fin 6} (hi : k ≠ i) (hj : k ≠ j) :
    align σ i j k = σ k := by
  unfold align
  split
  · rfl
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem same_cut (σ : Relabelling) {i j : Fin 6} (h : matching i = matching j) :
    rename (align σ i j) matching = rename σ matching := by
  unfold align
  split
  · rfl
  funext k
  simp only [rename,Function.comp_apply,Equiv.symm_trans_apply,Equiv.symm_swap]
  by_cases hi : σ.symm k = i
  · simp [hi,h]
  by_cases hj : σ.symm k = j
  · simp [hj,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem ordered (σ : Relabelling) (ha : σ 0 < σ 1)
    (hb : σ 2 < σ 3) (hc : σ 4 < σ 5) : OrderedWithin matching σ := by
  have h : ∀ i j : Fin 6, i < j → matching i = matching j →
      i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3 ∨ i = 4 ∧ j = 5 := by decide
  intro i j hij he
  rcases h i j hij he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

theorem sorted_exists (σ : Relabelling) :
    ∃ ρ, OrderedWithin matching ρ ∧ rename ρ matching = rename σ matching := by
  let τ := align σ 0 1
  let υ := align τ 2 3
  let ρ := align υ 4 5
  have h : OrderedWithin matching ρ := by
    apply ordered
    · have h0 : ρ 0 = τ 0 :=
        (unaffected υ (i:=4) (j:=5) (k:=0) (by decide) (by decide)).trans
          (unaffected τ (i:=2) (j:=3) (k:=0) (by decide) (by decide))
      have h1 : ρ 1 = τ 1 :=
        (unaffected υ (i:=4) (j:=5) (k:=1) (by decide) (by decide)).trans
          (unaffected τ (i:=2) (j:=3) (k:=1) (by decide) (by decide))
      rw [h0,h1]
      exact aligned σ (i:=0) (j:=1) (by decide)
    · have h2 : ρ 2 = υ 2 := unaffected υ (i:=4) (j:=5) (k:=2) (by decide) (by decide)
      have h3 : ρ 3 = υ 3 := unaffected υ (i:=4) (j:=5) (k:=3) (by decide) (by decide)
      rw [h2,h3]
      exact aligned τ (i:=2) (j:=3) (by decide)
    exact aligned υ (i:=4) (j:=5) (by decide)
  have he : rename ρ matching = rename σ matching :=
    (same_cut υ (i:=4) (j:=5) (by decide)).trans
      ((same_cut τ (i:=2) (j:=3) (by decide)).trans (same_cut σ (i:=0) (j:=1) (by decide)))
  exact ⟨ρ,h,he⟩

theorem every_matching (σ : Relabelling) :
    (profile (complete 6) 3 (rename σ matching)).coeff 2 = 0 := by
  obtain ⟨ρ,h,he⟩ := sorted_exists σ
  have ha : (fun i j => complete 6 (ρ i) (ρ j)) = complete 6 := rfl
  rw [← he,profile_transport (complete 6) 3 matching h,ha,missing]

/-- Only the three indicated pairs survive. -/
theorem matching_sum (E : Fin 6 → Fin 6 → ℕ) :
    internal matching E = E 0 1 + E 2 3 + E 4 5 := by
  have h : ∀ i j : Fin 6, i < j ∧ matching i = matching j ↔
      i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3 ∨ i = 4 ∧ j = 5 := by decide
  have row (i : Fin 6) : (∑ j, if i < j ∧ matching i = matching j then E i j else 0) =
      (if i = 0 then E 0 1 else 0) + (if i = 2 then E 2 3 else 0) +
      (if i = 4 then E 4 5 else 0) := by
    fin_cases i <;> simp [h]
  simp [internal,row,sum_add_distrib]

def avoids (G : Multi 6) : Prop :=
  ∀ σ : Relabelling, edgeValue G.edge (σ 0) (σ 1) +
    edgeValue G.edge (σ 2) (σ 3) + edgeValue G.edge (σ 4) (σ 5) ≠ 2

theorem no_two {G : Multi 6} (h : Fits (profile (complete 6) 3) G) : avoids G := by
  intro σ he
  apply h (rename σ matching)
  rw [Multi.score,h.loopless,zero_add,internal_rename,matching_sum,he,every_matching]

end Six

end CommonGraphs

end
end CommutingLifts
