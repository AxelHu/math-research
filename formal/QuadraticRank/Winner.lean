import QuadraticRank.Budget

/-! A two-dimensional common projection strictly beats all output
constructions for the thirteen specified weights. -/
namespace QuadraticRank.Example
open Finset

theorem first_budget : data.first = 2 := by
  have h₂ : (2:ℤ) ∈ data.budgets := data.mem_budgets.mpr ⟨by decide,by decide⟩
  have eq : data.kept 2 = data.j data.k := by
    change data.j 2 + (4-2) = data.j 4
    rw [actual_counts (c:=2) (by decide) (by decide),actual_counts (c:=4) (by decide) (by decide)]
    decide +kernel
  have hle := data.first_le h₂ eq
  have hge := (data.mem_budgets.mp data.first_spec.1).1
  have ne : data.first ≠ 1 := by
    intro h
    have hn := data.first_spec.2
    rw [h] at hn
    change data.j 1 + (4-1) = data.j 4 at hn
    rw [actual_counts (c:=1) (by decide) (by decide),
        actual_counts (c:=4) (by decide) (by decide)] at hn
    exact (by decide +kernel : counts 1 + (4-1) ≠ counts 4) hn
  omega

theorem costs (c : ℤ) (hc : c ∈ data.budgets) :
    2*54 ≤ data.input 1 c ∧ 2*54 < data.output 1 c ∧
    2*50 ≤ data.input 0 c ∧ 2*50 < data.output 0 c ∧
    (data.input 1 c = 2*54 ↔ c = 2) ∧ (data.input 0 c = 2*50 ↔ c = 2) := by
  have ⟨lo,hi⟩ := data.mem_budgets.mp hc
  change c ≤ 4 at hi
  unfold Profile.input Profile.output Profile.loss Profile.kept
  rw [actual_counts lo hi]
  have hk : data.k = 4 := rfl
  have hr : data.r = 13 := by
    change ((Fintype.card (Fin 13) : ℕ) : ℤ) = _
    rw [Fintype.card_fin]
    decide
  rw [hk,hr]
  interval_cases c <;> decide +kernel

theorem attained :
    data.input 1 data.first = 2*54 ∧ data.input 0 data.first = 2*50 := by
  have h := costs data.first data.first_spec.1
  exact ⟨h.2.2.2.2.1.mpr first_budget,h.2.2.2.2.2.mpr first_budget⟩

theorem minima :
    (data.allCosts 1).min' (data.allCosts_nonempty 1) = 2*54 ∧
    (data.allCosts 0).min' (data.allCosts_nonempty 0) = 2*50 := by
  have minimum (e w : ℤ) (hw : data.input e data.first = w)
      (h : ∀ c ∈ data.budgets, w ≤ data.input e c ∧ w < data.output e c) :
      (data.allCosts e).min' (data.allCosts_nonempty e) = w := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_,data.first_spec.1,hw⟩))
    have hm := Finset.min'_mem (data.allCosts e) (data.allCosts_nonempty e)
    rcases Finset.mem_union.mp hm with a|a <;> obtain ⟨c,hc,hc'⟩ := Finset.mem_image.mp a
    · exact (h c hc).2.le.trans_eq hc'
    · exact (h c hc).1.trans_eq hc'
  exact ⟨minimum _ _ attained.1 (fun c h => ⟨(costs c h).1,(costs c h).2.1⟩),
    minimum _ _ attained.2 (fun c h => ⟨(costs c h).2.2.1,(costs c h).2.2.2.1⟩)⟩

end QuadraticRank.Example
