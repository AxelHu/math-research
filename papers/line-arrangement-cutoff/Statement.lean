import LineArrangementCutoff

open LineArrangementCutoff Finset Module

/-! The simple graph statement, in terms of neighbor sets. -/
section Graphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : ι → ℕ} {P : (ι → Finset ι) → Prop}

#print Valid
#print Exchange
#print Family
#print Matched

example (nonempty : ∃ g, P g) (valid : ∀ {g}, P g → Valid a g)
    (swap : ∀ {g i h}, P g → (g i).card = 2 → i ≠ h → h ∉ g i →
      ∃ y v, P y ∧ Exchange g y i h v) :
    ∃ g, P g ∧ ∃ i v, (g i).card = 2 ∧ (g v).card = 2 ∧ v ∈ g i := by
  have fam : Family a P := ⟨nonempty, valid, fun hg hi => swap hg (mem_lows.mp hi)⟩
  obtain ⟨g, hg, i, hi, v, he, hv⟩ := fam.adjacent
  exact ⟨g, hg, i, v, mem_lows.mp hi, mem_lows.mp hv, he⟩

example (n : ℕ) (hn : Fintype.card ι = 2 * n + 3)
    (nonempty : ∃ g, P g) (valid : ∀ {g}, P g → Valid a g)
    (swap : ∀ {g i h}, P g → (g i).card = 2 → i ≠ h → h ∉ g i →
      ∃ y v, P y ∧ Exchange g y i h v) :
    (∀ i, a i = 0) ∧
      (∀ (g : ι → Finset ι) (c : ι), (∀ i, i ∉ g i) →
        (∀ i j, i ∈ g j → j ∈ g i) → (∀ i, i ≠ c → c ∈ g i) →
        (∀ i, i ≠ c → (g i).card = 2) → P g) := by
  have fam : Family a P := ⟨nonempty, valid, fun hg hi => swap hg (mem_lows.mp hi)⟩
  exact ⟨fam.labels_zero n hn, fun _ _ l s h d => fam.matched n hn ⟨l, s, h, d⟩⟩

end Graphs

section Products

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

example {r : ℕ} (x : Fin r → A) (hsq : ∀ a, x a ^ 2 = 0)
    (hne : (∏ a, x a) ≠ 0) (i : ℕ) (V : Submodule K A) [Module.Finite K V]
    (hV : ∀ T : Finset (Fin r), T.card = i → (∏ a ∈ T, x a) ∈ V) :
    r.choose i ≤ finrank K V := by
  simpa only [card_univ, Fintype.card_fin] using
    layer_bound (s := univ) x (fun a _ => hsq a) hne i V
      (fun T hT => hV T (mem_powersetCard.mp hT).2)

#check subproducts_independent
#check cutoff

end Products
