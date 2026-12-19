import PlaneDiagonals

open Finset LineArrangementCutoff PlaneDiagonals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : ℕ} {a : ι → ℕ} {P : (ι → Finset ι) → Prop}

example (m q : ℕ) (hd : D + m + 4 = 2 * Fintype.card ι)
    (nonempty : ∃ g, P g)
    (loopless : ∀ {g}, P g → ∀ i, i ∉ g i)
    (symm : ∀ {g}, P g → ∀ i j, i ∈ g j → j ∈ g i)
    (lower : ∀ {g}, P g → ∀ i, D ≤ 2 * (g i).card)
    (positive : ∀ {g}, P g → ∀ i, 0 < a i → D + 2 * a i ≤ (g i).card)
    (total : ∀ {g}, P g → (∑ i, ((g i).card - 2 * (a i : ℤ))) =
      (Fintype.card ι : ℤ) * (Fintype.card ι - (1 : ℤ)) - 2 * q)
    (moves : ∀ {g i j}, P g → a i = 0 → i ≠ j → j ∉ g i → (g i).card < D →
      ∃ A : Finset ι, D ≤ (g i).card + A.card ∧ ∀ v ∈ A, ∃ y, P y ∧ Exchange g y i j v) :
    q ≤ (m + 2) * (m + 4) / 8 := by
  have rules : Rules D a P := by
    refine ⟨nonempty, loopless, symm, lower, positive, ?_⟩
    intro g i j hg ha hij hn H hH
    obtain ⟨A, hc, he⟩ := moves hg ha hij hn (by omega)
    have hnot : ¬ A ⊆ g i ∩ H := fun h => by have := card_le_card h; omega
    obtain ⟨v, hv, hv'⟩ := not_subset.mp hnot
    obtain ⟨y, hy, ex⟩ := he v hv
    exact ⟨y, v, hy, fun h => hv' (mem_inter.mpr ⟨ex.remove, h⟩), ex⟩
  exact rules.cutoff m q total hd

example (h k q : ℕ) (he : Fintype.card ι = h + k + 3)
    (hq : 2 * q = (k + 1) * (k + 2)) (R : Rules (2 * h + 2) a P)
    (T : Total a P (mass (Fintype.card ι) q)) :
    (∀ i, a i = 0) ∧ (∀ B : Finset ι, B.card = h + 1 → ∀ g : Graph ι,
      (∀ i, i ∉ g i) → (∀ i j, i ∈ g j → j ∈ g i) → (∀ b ∈ B, ∀ i, i ≠ b → b ∈ g i) →
      (∀ i ∉ B, (g i).card = B.card) → P g) := by
  obtain ⟨hz, hmem⟩ := even_support h k q he hq R T
  exact ⟨hz, fun B hb g l symm u d => hmem B hb g
    ⟨l, symm, u, fun i hi => by rw [d i hi]⟩⟩

example (h n q : ℕ) (he : Fintype.card ι = h + 2 * n + 3)
    (hq : 2 * q + 1 = (2 * n + 1)^2) (R : Rules (2 * h + 3) a P)
    (T : Total a P (mass (Fintype.card ι) q)) :
    (∀ i, a i = 0) ∧ (∀ B : Finset ι, B.card = h + 1 → ∀ g : Graph ι,
      (∀ i, i ∉ g i) → (∀ i j, i ∈ g j → j ∈ g i) → (∀ b ∈ B, ∀ i, i ≠ b → b ∈ g i) →
      (∀ i ∉ B, (g i).card = B.card + 1) → P g) := by
  obtain ⟨hz, hmem⟩ := odd_support h n q he hq R T
  exact ⟨hz, fun B hb g l symm u d => hmem B hb g
    ⟨l, symm, u, fun i hi => by rw [d i hi]⟩⟩
