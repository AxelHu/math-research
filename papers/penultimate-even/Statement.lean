import PenultimateEven

/-! The support theorem in the notation of the paper.  The count of
distinct possible deletions is expanded in the hypotheses. -/
open Finset LineArrangementCutoff PlaneDiagonals PenultimateEven

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : ι → ℕ} {P : Graph ι → Prop} {t h q : ℕ}

example (he : Fintype.card ι = t+h+4) (ht : 2 ≤ t)
    (hq : 2*q = t*(t+3))
    (nonempty : ∃ g, P g)
    (loopless : ∀ {g}, P g → ∀ i, i ∉ g i)
    (symm : ∀ {g}, P g → ∀ i j, i ∈ g j → j ∈ g i)
    (lower : ∀ {g}, P g → ∀ i, a i = 0 → h+2 ≤ (g i).card)
    (positive : ∀ {g}, P g → ∀ i, 0 < a i → 2*h+4 + 2 * a i ≤ (g i).card)
    (total : ∀ {g}, P g → (∑ i, ((g i).card - 2 * (a i : ℤ))) =
      (Fintype.card ι : ℤ) * (Fintype.card ι - (1 : ℤ)) - 2 * q)
    (moves : ∀ {g i j}, P g → a i = 0 → i ≠ j → j ∉ g i → (g i).card < 2*h+4 →
      ∃ A : Finset ι, 2*h+4 ≤ (g i).card + A.card ∧ ∀ v ∈ A, ∃ y, P y ∧ Exchange g y i j v)
    (orders : (∀ i, a i = 0) → ∀ H : Finset ι, H.card = h → ∀ g, P g →
      (∀ i ∈ H, ∀ j, j ≠ i → j ∈ g i) → ∀ c, Universal (induced H g) c →
        CenterOrders.WalkInput (induced {c} (induced H g))) :
    ∃ g i, P g ∧ a i = 0 ∧ (univ.erase i \ g i).card = t+1 := by
  have R : Rules (2*h+4) a P := by
    refine ⟨nonempty,loopless,symm,?_,positive,?_⟩
    · intro g hg i
      have := lower hg i
      have := positive hg i
      omega
    intro g i j hg ha hij hn H hH
    obtain ⟨A,hc,ha'⟩ := moves hg ha hij hn (by omega)
    have hnot : ¬ A ⊆ g i ∩ H := fun h => by have := card_le_card h; omega
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hnot
    obtain ⟨y,hy,ex⟩ := ha' v hv
    exact ⟨y,v,hy,fun h => hv' (mem_inter.mpr ⟨ex.remove,h⟩),ex⟩
  have T : Total a P (totalValue (Fintype.card ι) t) := by
    intro g hg
    refine (total hg).trans ?_
    unfold totalValue
    have hq' : 2 * (q : ℤ) = (t : ℤ)*(t+3) := by exact_mod_cast hq
    rw [hq']
  exact CenterOrders.support R T he ht orders

/-- A zero order on every closed walk forces the two
neighbors of each vertex in the cycle graph to be adjacent. -/
example {g : Graph ι} (G : Cycles g) (H : CenterOrders.WalkInput g)
    {i j k : ι} (hj : j ∈ g i) (hk : k ∈ g i) (hne : j ≠ k) :
    k ∈ g j := by
  obtain ⟨_,c⟩ := CenterOrders.from_swaps (CenterOrders.potential H)
  exact c.triangle G hj hk hne
