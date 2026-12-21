import EntropySlopes.CommonNeighbours

/-!
# Four-step paths in a weighted relation

After pruning one column, every two retained ends have many choices of
a middle vertex, and many independent choices of the two right vertices.
-/

open Finset

noncomputable section

namespace EntropySlopes

variable {α : Type*} [DecidableEq α] {p : α → ℝ}

theorem mass_union_le (hp : ∀ x, 0 ≤ p x) (A B : Finset α) :
    mass p (A ∪ B) ≤ mass p A + mass p B := by
  have h : mass p (A ∪ B) + mass p (A ∩ B) = mass p A + mass p B :=
    sum_union_inter
  exact (le_add_of_nonneg_right (mass_nonneg hp _)).trans_eq h

theorem mass_sdiff {A B : Finset α} (h : A ⊆ B) :
    mass p (B \ A) + mass p A = mass p B := sum_sdiff h

namespace Graph

variable {U : Finset α} {N : α → Finset α} {η : ℝ}

/-- Good middle vertices can depend on both ends. -/
theorem many_middles (hp : ∀ x, 0 ≤ p x) (hU : mass p U ≤ 1)
    (hN : ∀ x ∈ U, N x ⊆ U) (hη : 0 < η)
    (hedge : η ≤ ∑ x ∈ U, p x * mass p (N x)) :
    ∃ D ⊆ U, η / 4 ≤ mass p D ∧
      ∀ x ∈ D, ∀ z ∈ D, ∃ H ⊆ U, η / 4 ≤ mass p H ∧
        ∀ v ∈ H, η^3 / 256 ≤ mass p (N x ∩ N v) ∧
                    η^3 / 256 ≤ mass p (N z ∩ N v) := by
  obtain ⟨B, hB, hb, hbad⟩ := typical_column hp hU hN hη hedge
  let W (x : α) := B.filter fun z => mass p (N x ∩ N z) < η^3 / 256
  let L := B.filter fun x => mass p B / 4 < mass p (W x)
  have hL : L ⊆ B := filter_subset _ _
  have hb0 : 0 < mass p B := by linarith
  have hLsmall : mass p L ≤ mass p B / 2 := by
    have h₁ : mass p L * (mass p B / 4) ≤
        ∑ x ∈ L, p x * mass p (W x) := by
      rw [mass, sum_mul]
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (le_of_lt (mem_filter.mp hx).2) (hp x)
    have h₂ : ∑ x ∈ L, p x * mass p (W x) ≤ badMass p N (η^3/256) B :=
      sum_le_sum_of_subset_of_nonneg hL fun x _ _ =>
        mul_nonneg (hp x) (mass_nonneg hp _)
    apply le_of_mul_le_mul_right _ hb0
    linarith
  have hlight (x : α) (hx : x ∈ B \ L) : mass p (W x) ≤ mass p B / 4 := by
    obtain ⟨hxb,hxl⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun h => hxl (mem_filter.mpr ⟨hxb,h⟩)
  refine ⟨B \ L, sdiff_subset.trans hB, ?_, ?_⟩
  · linarith only [mass_sdiff (p := p) hL, hb, hLsmall]
  intro x hx z hz
  have hW : W x ∪ W z ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
  refine ⟨B \ (W x ∪ W z), sdiff_subset.trans hB, ?_, ?_⟩
  · linarith only [mass_sdiff (p := p) hW, hb, mass_union_le hp (W x) (W z),
      hlight x hx, hlight z hz]
  intro v hv
  obtain ⟨hvb,hvw⟩ := mem_sdiff.mp hv
  exact ⟨le_of_not_gt fun h => hvw (mem_union_left _ (mem_filter.mpr ⟨hvb,h⟩)),
    le_of_not_gt fun h => hvw (mem_union_right _ (mem_filter.mpr ⟨hvb,h⟩))⟩

/-- The triple records the middle vertex and both right vertices. -/
def triples (N : α → Finset α) (x z : α) (H : Finset α) :
    Finset (Σ _ : α, α × α) :=
  H.sigma fun v => (N x ∩ N v) ×ˢ (N z ∩ N v)

omit [DecidableEq α] in
theorem mass_to_count {L : ℝ} (hpL : ∀ x, p x * L ≤ 1) (A : Finset α) :
    mass p A * L ≤ A.card := by
  rw [mass, sum_mul]
  exact (sum_le_sum (s := A) (fun x _ => hpL x)).trans_eq (by simp)

theorem triple_count {H : Finset α} {x z : α} {L : ℝ} (hL : 0 < L)
    (hpL : ∀ u, p u * L ≤ 1) (hη : 0 < η) (hH : η / 4 ≤ mass p H)
    (hm : ∀ v ∈ H, η^3 / 256 ≤ mass p (N x ∩ N v) ∧
                       η^3 / 256 ≤ mass p (N z ∩ N v)) :
    η^7 * L^3 / 2^18 ≤ (triples N x z H).card := by
  let q := η^3 / 256 * L
  have hq : 0 ≤ q := by unfold q; positivity
  have hcard := (mul_le_mul_of_nonneg_right hH hL.le).trans (mass_to_count hpL H)
  rw [triples, card_sigma, Nat.cast_sum]
  calc
    _ = (η / 4 * L) * (q * q) := by unfold q; ring
    _ ≤ (H.card : ℝ) * (q * q) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hq hq)
    _ = ∑ _ ∈ H, q * q := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      rw [card_product, Nat.cast_mul]
      have h₁ := (mul_le_mul_of_nonneg_right (hm v hv).1 hL.le).trans (mass_to_count hpL _)
      have h₂ := (mul_le_mul_of_nonneg_right (hm v hv).2 hL.le).trans (mass_to_count hpL _)
      exact mul_le_mul h₁ h₂ hq (by positivity)

end Graph
end EntropySlopes
