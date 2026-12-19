import CoordinateLaws.CapSecants

/-! Finite turning-point comparisons. The input is a uniform error bound
for the normalized secant difference. Neither the sign at a jump nor
an asymptotic expansion is postulated. A zero difference loses the cap. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical

def squareAverage (x y d : ℝ) : ℝ :=
  ((x - d)^2 + (x - d) * (y - d) + (y - d)^2) / 3

theorem squareAverage_diff (l j d : ℝ) :
    squareAverage l (l + 1) d - squareAverage (l - j) l d =
      (j + 1) * (l - d + (1 - j) / 3) := by
  unfold squareAverage
  ring

def GapFit (D : ℕ → ℕ → ℝ) (L : ℕ) (d ε : ℝ) : Prop :=
  ∀ l ∈ Icc 1 L, ∀ j ∈ Icc 1 l, ∃ C : ℝ, 0 < C ∧
    |D l j / C - ((l : ℝ) - d + (1 - (j : ℝ)) / 3)| < ε

def missingCaps (D : ℕ → ℕ → ℝ) (L : ℕ) : Finset ℕ :=
  (Icc 1 L).filter fun l => D l l ≤ 0

def penalty (x : ℝ) : ℕ := ⌈3 * (x - 1) / 2⌉₊

variable {D : ℕ → ℕ → ℝ} {L l j : ℕ} {d ε : ℝ}

theorem GapFit.nonpos (h : GapFit D L d ε) (hl : l ∈ Icc 1 L)
    (hj : j ∈ Icc 1 l) (hD : D l j ≤ 0) :
    (l : ℝ) - d + (1 - (j : ℝ)) / 3 < ε := by
  obtain ⟨C, hC, he⟩ := h l hl j hj
  linarith only [(abs_lt.mp he).1, div_nonpos_of_nonpos_of_nonneg hD hC.le]

theorem GapFit.pos (h : GapFit D L d ε) (hl : l ∈ Icc 1 L) (hD : 0 < D l l) :
    -ε < (l : ℝ) - d + (1 - (l : ℝ)) / 3 := by
  obtain ⟨C, hC, he⟩ := h l hl l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, le_rfl⟩)
  linarith only [(abs_lt.mp he).2, div_pos hD hC]

theorem GapFit.last_test (h : GapFit D L d ε) (he : ε ≤ 1 / 6) (hl : l ∈ Icc 1 L) :
    (∀ j ∈ Icc 1 l, 0 < D l j) ↔ 0 < D l l := by
  refine ⟨fun hD => hD l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, le_rfl⟩), ?_⟩
  intro hD j hj
  rcases (mem_Icc.mp hj).2.eq_or_lt with heq | hlt
  · rwa [heq]
  by_contra! hj'
  have hjl : (j : ℝ) + 1 ≤ l := by exact_mod_cast hlt
  linarith only [hjl, he, h.pos hl hD, h.nonpos hl hj hj']

theorem GapFit.initial (h : GapFit D L d ε) (he : ε ≤ 1 / 3)
    (hl : l ∈ missingCaps D L) (hj : j ∈ Icc 1 l) : j ∈ missingCaps D L := by
  obtain ⟨hl', hD⟩ := mem_filter.mp hl
  obtain ⟨hj', hjl⟩ := mem_Icc.mp hj
  have hu := mem_Icc.mpr ⟨hj', hjl.trans (mem_Icc.mp hl').2⟩
  refine mem_filter.mpr ⟨hu, ?_⟩
  rcases hjl.eq_or_lt with heq | hlt
  · rwa [heq]
  by_contra! hd
  have hjl' : (j : ℝ) + 1 ≤ l := by exact_mod_cast hlt
  have hl'' := mem_Icc.mpr ⟨(mem_Icc.mp hl').1, le_refl l⟩
  linarith only [hjl', he, h.pos hu hd, h.nonpos hl' hl'' hD]

theorem GapFit.block (h : GapFit D L d ε) (he : ε ≤ 1 / 3) :
    missingCaps D L = Icc 1 (missingCaps D L).card := by
  apply eq_of_subset_of_card_le _ (by simp [Nat.card_Icc])
  intro l hl
  have hsub : Icc 1 l ⊆ missingCaps D L := fun _ hj => h.initial he hl hj
  refine mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hl).1).1, ?_⟩
  simpa [Nat.card_Icc] using card_le_card hsub

theorem penalty_test {x : ℝ} (hl : 1 ≤ l) :
    l ≤ penalty x ↔ (2 * (l : ℝ) + 1) / 3 < x := by
  cases l with
  | zero => omega
  | succ n =>
    rw [Nat.succ_le_iff, penalty, Nat.lt_ceil, Nat.cast_succ]
    constructor <;> intro h <;> linarith only [h]

theorem GapFit.sandwich (h : GapFit D L d ε) (hL : penalty (d - ε) ≤ L) :
    penalty (d - ε) ≤ (missingCaps D L).card ∧
      (missingCaps D L).card ≤ penalty (d + ε) := by
  have lower : Icc 1 (penalty (d - ε)) ⊆ missingCaps D L := by
    intro l hl
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hl
    have hu := mem_Icc.mpr ⟨hlo, hhi.trans hL⟩
    refine mem_filter.mpr ⟨hu, ?_⟩
    by_contra! hD
    linarith only [(penalty_test hlo).mp hhi, h.pos hu hD]
  have upper : missingCaps D L ⊆ Icc 1 (penalty (d + ε)) := by
    intro l hl
    obtain ⟨hl', hD⟩ := mem_filter.mp hl
    have hlo := (mem_Icc.mp hl').1
    refine mem_Icc.mpr ⟨hlo, (penalty_test hlo).mpr ?_⟩
    linarith only [h.nonpos hl' (mem_Icc.mpr ⟨hlo, le_rfl⟩) hD]
  constructor
  · simpa [Nat.card_Icc] using card_le_card lower
  simpa [Nat.card_Icc] using card_le_card upper

theorem GapFit.nine_tests (h : GapFit D L d ε) (hL : 9 ≤ L)
    (hd : d + ε ≤ 7) : missingCaps D L = missingCaps D 9 := by
  ext l
  simp only [missingCaps, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hD⟩
    refine ⟨⟨hlo, ?_⟩,hD⟩
    by_contra! hlt
    have hl : (10 : ℝ) ≤ l := by exact_mod_cast hlt
    have hu := mem_Icc.mpr ⟨hlo,hhi⟩
    linarith only [hl, hd, h.nonpos hu (mem_Icc.mpr ⟨hlo, le_rfl⟩) hD]
  rintro ⟨⟨hlo,hhi⟩,hD⟩
  exact ⟨⟨hlo,hhi.trans hL⟩,hD⟩

end CoordinateLaws.Optimal
