import CoordinateLaws.GapCount
import CoordinateLaws.FourPrefixes

/-! A conditional exact formula for the original number of active
orders. The assumptions concern secants, not the number of active caps. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical

theorem interval_split (s : Finset ℕ) {a b t : ℕ} (hab : a ≤ b) (hbt : b ≤ t) :
    (s ∩ Ico a t).card = (s ∩ Ico a b).card + (s ∩ Ico b t).card := by
  have he : s ∩ Ico a t = (s ∩ Ico a b) ∪ (s ∩ Ico b t) := by
    ext i
    simp only [mem_inter,mem_Ico,mem_union]
    grind
  have hd : Disjoint (s ∩ Ico a b) (s ∩ Ico b t) := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact ((mem_Ico.mp (mem_inter.mp hi).2).2).not_ge (mem_Ico.mp (mem_inter.mp hi').2).1
  rw [he,card_union_of_disjoint hd]

variable {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℕ} {a b t k : ℕ}

theorem flat_entropy (hn : 0 < k) (h : ∀ i, k ≤ c i) :
    capEntropy c k = log (Fintype.card ι) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr hn
  have hc (i : ι) : cap c k i = k := min_eq_right (h i)
  have hm : mass (cap c k) = (Fintype.card ι : ℝ) * k := by
    simp [mass,hc]
  have he : meanLog (cap c k) = log k := by
    rw [meanLog,div_eq_iff (hm.symm ▸ mul_pos hcard hk : 0 < mass (cap c k)).ne',
      mul_comm (log _),mass,sum_mul]
    simp only [hc]
  rw [capEntropy,entropy,he,hm,log_mul hcard.ne' hk.ne']
  ring

theorem leading_min (hc : ∀ i, 0 < c i) (ha : ∀ i, a ≤ c i)
    (hk : k ∈ leadingCaps c) : a ≤ k := by
  by_contra! hlt
  obtain ⟨hk',h⟩ := mem_filter.mp hk
  have hp := (mem_Icc.mp hk').1
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ham : a ∈ levels c := mem_Icc.mpr ⟨hp.trans hlt.le,(ha i).trans (le_largest c i)⟩
  have hpos := ((leadsBelow_iff hc hk').mp h a ham hlt).1
  rw [secant,flat_entropy hp (fun j => hlt.le.trans (ha j)),
    flat_entropy (hp.trans hlt.le) ha,sub_self,zero_div] at hpos
  exact (lt_irrefl _) hpos

theorem leading_total (hc : ∀ i, 0 < c i) (ha : ∀ i, a ≤ c i) :
    (leadingCaps c).card = (leadingCaps c ∩ Ico a (largest c)).card + 1 := by
  have he : leadingCaps c = insert (largest c) (leadingCaps c ∩ Ico a (largest c)) := by
    ext k
    rw [mem_insert,mem_inter,mem_Ico]
    constructor
    · intro hk
      rcases (mem_Icc.mp (mem_filter.mp hk).1).2.eq_or_lt with h | h
      · exact Or.inl h
      exact Or.inr ⟨hk,leading_min hc ha hk,h⟩
    rintro (rfl | h)
    · exact top_leads hc
    exact h.1
  have hn : largest c ∉ leadingCaps c ∩ Ico a (largest c) := by
    intro h
    exact (lt_irrefl _) (mem_Ico.mp (mem_inter.mp h).2).2
  exact (congrArg Finset.card he).trans (card_insert_of_notMem hn)

theorem count_three_gaps (hc : ∀ i, 0 < c i) (ha : ∀ i, a ≤ c i)
    (h₁ : regularGap c a b) (h₂ : regularGap c b t) (h₃ : regularGap c t (largest c)) :
    (vertices c).card + (skippedNine c b).card + (skippedNine c t).card +
      (skippedNine c (largest c)).card = (largest c - a) + 1 + (properUpper c).card := by
  have h₁' := h₁.length
  have h₂' := h₂.length
  have h₃' := h₃.length
  rw [count_caps_upper hc, leading_total hc ha,
    interval_split (leadingCaps c) (a := a) (b := b) (t := largest c) (by omega) (by omega),
    interval_split (leadingCaps c) (a := b) (b := t) (t := largest c) (by omega) (by omega)]
  have ha' := h₁.count hc
  have hb' := h₂.count hc
  have ht' := h₃.count hc
  omega

theorem four_height_count (hc : ∀ i, 0 < c i)
    (hset : ∀ i, c i = a ∨ c i = b ∨ c i = t ∨ c i = largest c)
    (h₁ : regularGap c a b) (h₂ : regularGap c b t) (h₃ : regularGap c t (largest c))
    (horder : orderedPrefixes c b t) :
    (vertices c).card + (skippedNine c b).card + (skippedNine c t).card +
      (skippedNine c (largest c)).card = 4 + largest c - a := by
  have h₁' := h₁.length
  have h₂' := h₂.length
  have h₃' := h₃.length
  have ha : ∀ i, a ≤ c i := by
    intro i
    have hi := hset i
    omega
  have hupper := four_prefix_count (a := a) hc (by omega) (by omega) (by omega) hset horder
  have hcount := count_three_gaps hc ha h₁ h₂ h₃
  omega

end CoordinateLaws.Optimal
