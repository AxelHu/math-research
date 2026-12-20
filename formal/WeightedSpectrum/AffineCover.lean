import WeightedSpectrum.AffineBoxes

/-! The finite spatial cover indexed only by the total numbers h and l
of high and low symbols. Neither the path nor its first minimum is
revealed to the observer. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Finset
variable (S : System)

def indices (h l : ℕ) : Finset (ℕ × ℕ) :=
  ((range (h+1)) ×ˢ (range (l+1))).filter fun p =>
    p.1 + p.2 ≤ l ∧ l - (p.1 + p.2) ≤ h - p.1

def cells (R : ℝ) (h l : ℕ) : Finset ℕ :=
  (indices h l).biUnion fun p => S.stage R p.1 p.2

theorem cells_mem {w : Word} {x R : ℝ} (hw : S.Valid w)
    (hx : x ∈ Set.Icc (0 : ℝ) 2) (hR : 0 ≤ R) :
    ⌊R * S.act w x⌋₊ ∈ S.cells R (highs w) (lows w) := by
  obtain ⟨u, v, k, j, t, rfl, hp, hv⟩ := split w
  obtain ⟨hu, hv'⟩ := (S.valid_append u v).mp hw
  refine mem_biUnion.mpr ⟨(k, j), ?_, S.stage_mem hp hu hv' hx hR⟩
  simp only [indices, mem_filter, mem_product, mem_range, highs_append, lows_append,
    hp.counts.1, hp.counts.2]
  have := hv.counts
  omega

theorem indices_bound (h l : ℕ) : (indices h l).card ≤ (h+1)*(l+1) := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product, card_range, card_range]

theorem cells_card {R : ℝ} {h l : ℕ} (hR : 0 ≤ R) (hr : R * S.ratio h l ≤ 1) :
    ((S.cells R h l).card : ℝ) ≤ 4 * ((h : ℝ)+1) * ((l : ℝ)+1) * S.budget h l := by
  have hb := S.budget_ge h l
  calc
    _ ≤ (indices h l).card * (4 * S.budget h l) := by
      apply card_union_real
      rintro ⟨k, j⟩ hp
      simp only [indices, mem_filter, mem_product, mem_range] at hp
      obtain ⟨⟨hk, _⟩, hkj, hj⟩ := hp
      have he : k + (h-k) = h := by omega
      have hf : k+j + (l-(k+j)) = l := by omega
      have hup : R * S.ratio (k+(h-k)) (k+j+(l-(k+j))) ≤ 1 := by rwa [he, hf]
      simpa only [he, hf] using S.stage_card hR hj hup
    _ ≤ (((h+1)*(l+1) : ℕ) : ℝ) * (4 * S.budget h l) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (indices_bound h l)) (by linarith only [hb])
    _ = _ := by push_cast; ring

/-- One common cover for the continuations of every word of this type. -/
theorem grouped_cover {R : ℝ} {h l : ℕ} (hR : 0 ≤ R) (hr : R * S.ratio h l ≤ 1) :
    ∃ C : Finset ℕ, (C.card : ℝ) ≤ 4 * ((h : ℝ)+1) * ((l : ℝ)+1) *
        S.highBudget^h * S.lowBudget^l ∧
      ∀ w : Word, S.Valid w → highs w = h → lows w = l →
        ∀ x ∈ Set.Icc (0 : ℝ) 2, ⌊R * S.act w x⌋₊ ∈ C := by
  refine ⟨S.cells R h l, ?_, ?_⟩
  · rw [mul_assoc _ (S.highBudget^h)]
    exact S.cells_card hR hr
  · rintro w hw rfl rfl x hx
    exact S.cells_mem hw hx hR

end WeightedSpectrum.Affine.System
