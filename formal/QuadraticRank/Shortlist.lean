import QuadraticRank.Descent

/-! The exact minimum as a minimum over just the jumping output
budgets and a single projection budget. The proof also specifies
which terms may tie. -/
namespace QuadraticRank.Profile

variable (P : Profile) {e z : ℤ}

def allCosts (e : ℤ) : Finset ℤ :=
  P.budgets.image (P.output e) ∪ P.budgets.image (P.input e)

def jumps : Finset ℤ :=
  P.budgets.filter (fun d => d = 1 ∨ (d < P.k ∧ P.j (d-1)+1 < P.j d))

def shortlist (e : ℤ) : Finset ℤ :=
  insert (P.input e P.first) (P.jumps.image (P.output e))

theorem shortlist_nonempty (e : ℤ) : (P.shortlist e).Nonempty :=
  ⟨_, Finset.mem_insert_self _ _⟩

theorem shortlist_subset (e : ℤ) : P.shortlist e ⊆ P.allCosts e := by
  intro z hz
  rcases Finset.mem_insert.mp hz with h|h
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,P.first_spec.1,h.symm⟩)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨i,(Finset.mem_filter.mp hi).1,rfl⟩)

theorem allCosts_nonempty (e : ℤ) : (P.allCosts e).Nonempty :=
  (P.shortlist_nonempty e).mono (P.shortlist_subset e)

theorem minimum_in_shortlist (he : 0 ≤ e) (hz : z ∈ P.allCosts e)
    (hmin : ∀ y ∈ P.allCosts e, z ≤ y) : z ∈ P.shortlist e := by
  have hout (i : ℤ) (hi : i ∈ P.budgets) : z ≤ P.output e i :=
    hmin _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  have hin (i : ℤ) (hi : i ∈ P.budgets) : z ≤ P.input e i :=
    hmin _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  rcases Finset.mem_union.mp hz with h|h
  · obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h
    by_cases hk : d = P.k
    · rw [hk] at eq
      have ha : z = P.input e P.first :=
        le_antisymm (hin _ P.first_spec.1) ((P.first_vs_last e).trans_eq eq)
      exact Finset.mem_insert.mpr (Or.inl ha)
    have hj := (P.output_minimizer he hd (fun i hi => eq.symm ▸ hout i hi)).resolve_right hk
    have hlt := lt_of_le_of_ne (P.mem_budgets.mp hd).2 hk
    have hm : d ∈ P.jumps := Finset.mem_filter.mpr
      ⟨hd, hj.imp id (fun h => ⟨hlt,h⟩)⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨d,hm,eq⟩)
  obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp h
  by_cases hcf : c = P.first
  · rw [hcf] at eq
    exact Finset.mem_insert.mpr (Or.inl eq.symm)
  rcases P.eliminate_input he hc hcf with h|h
  · exact ((hout c hc).not_gt (h.trans_eq eq)).elim
  exact ((hin _ P.first_spec.1).not_gt (h.trans_eq eq)).elim

/-- This identity holds even if multiple families share a minimum. -/
theorem reduced_minimum (he : 0 ≤ e) :
    (P.allCosts e).min' (P.allCosts_nonempty e) =
    (P.shortlist e).min' (P.shortlist_nonempty e) := by
  have hmin : ∀ y ∈ P.allCosts e, (P.allCosts e).min' (P.allCosts_nonempty e) ≤ y :=
    fun y hy => Finset.min'_le _ y hy
  apply le_antisymm
  · exact hmin _ (P.shortlist_subset e (Finset.min'_mem _ _))
  exact Finset.min'_le _ _ (P.minimum_in_shortlist he (Finset.min'_mem _ _) hmin)

end QuadraticRank.Profile
