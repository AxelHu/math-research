import CoordinateLaws.GapSecants

/-! Propagate a leading position back along a sequence of increasing
unit secants. The quadratic approximation is only needed for a bounded
number of positions at the right endpoint. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical

variable {S H : ℕ → ℝ} {a b m L l : ℕ} {d ε : ℝ}

def RecordStep (S H : ℕ → ℝ) (n : ℕ) : Prop :=
  0 < unitSecant S H n ∧ ∀ i, 2 ≤ i → i < n → unitSecant S H i < unitSecant S H n

theorem Separated.previous (hs : StrictMonoOn S (Icc 1 m : Set ℕ))
    {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (h : Separated (Icc 1 m) S H n)
    (hr : RecordStep S H n) : Separated (Icc 1 m) S H (n-1) := by
  have h₁ : n - 1 ∈ Icc 1 m := mem_Icc.mpr ⟨by omega,by omega⟩
  have h₂ : n ∈ Icc 1 m := mem_Icc.mpr ⟨by omega,hm⟩
  intro j hj hj'
  have hu : unitSecant S H n ≤ secant S H (n-1) j := by
    by_cases he : j = n
    · subst j
      exact le_rfl
    have hnj : n < j := by omega
    have hleft := hs h₁ h₂ (show n-1 < n by omega)
    have hright := hs h₂ hj hnj
    have heq : unitSecant S H n * (S n - S (n-1)) = H (n-1) - H n :=
      div_mul_cancel₀ _ (sub_pos.mpr hleft).ne'
    have hlt : unitSecant S H n < secant S H n j :=
      (h j hj hnj).2 _ h₁ (by omega)
    rw [secant,lt_div_iff₀ (sub_pos.mpr hright)] at hlt
    rw [secant,le_div_iff₀ (sub_pos.mpr (hleft.trans hright))]
    linarith only [hlt,heq]
  refine ⟨hr.1.trans_le hu,?_⟩
  intro i hi hik
  have hi' := (mem_Icc.mp hi).1
  obtain ⟨r,hr',hmax⟩ := (Icc (i+1) (n-1)).exists_max_image (unitSecant S H)
    (nonempty_Icc.mpr hik)
  obtain ⟨hir,hrn⟩ := mem_Icc.mp hr'
  have hle : secant S H i (n-1) ≤ unitSecant S H r :=
    secant_le_of_units hs hi' hik (by omega) fun k hk hk' =>
      hmax k (mem_Icc.mpr ⟨hk,hk'⟩)
  exact lt_of_le_of_lt hle ((hr.2 r (by omega) (by omega)).trans_le hu)

theorem GapFit.chain (h : GapFit (gapDelta S H b) L d ε)
    (hs : StrictMonoOn S (Icc 1 m : Set ℕ))
    (ha : 1 ≤ a) (hg : a + L < b) (hm : b ≤ m) (hL : 10 ≤ L)
    (he : ε ≤ 1/6) (hd : d + ε ≤ 7)
    (hfront : ∀ n, a < n → n ≤ b-L → RecordStep S H n)
    (hfar : ∀ l ∈ Icc 1 L, ∀ j, b < j → j ≤ m →
      unitSecant S H (b-l) < secant S H (b-l) j)
    (hl : l ∈ Icc 1 (b-a)) :
    Separated (Icc 1 m) S H (b-l) ↔ l ∉ missingCaps (gapDelta S H b) 9 := by
  obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl
  have hfront' := hfront (b-L) (by omega) le_rfl
  have hleft (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ b-L) :
      unitSecant S H n ≤ unitSecant S H (b-L) := by
    rcases hn'.eq_or_lt with heq | hlt
    · rw [heq]
    exact (hfront'.2 n hn hlt).le
  have local_test (r : ℕ) (hr : r ∈ Icc 1 L) :
      Separated (Icc 1 m) S H (b-r) ↔ r ∉ missingCaps (gapDelta S H b) 9 := by
    rw [h.separated_iff he hr (by omega) hm hs hfront'.1.le hleft (hfar r hr),
      ← h.nine_tests (by omega) hd]
    have hrb := (mem_Icc.mp hr).2
    simp only [missingCaps, mem_filter, hr, true_and, not_le, gapDelta,
      Nat.sub_add_cancel (show r ≤ b by omega), sub_pos]
  rcases le_or_gt l L with hsmall | hbig
  · exact local_test l (mem_Icc.mpr ⟨hl₁,hsmall⟩)
  have hout {r : ℕ} (hr : L ≤ r) : r ∉ missingCaps (gapDelta S H b) 9 := by
    intro hmem
    have hu := (mem_Icc.mp (mem_filter.mp hmem).1).2
    omega
  have propagate (r : ℕ) (hr : L ≤ r) (hr' : r ≤ b-a) :
      Separated (Icc 1 m) S H (b-r) := by
    induction r,hr using Nat.le_induction with
    | base => exact (local_test L (mem_Icc.mpr ⟨by omega,le_rfl⟩)).mpr (hout le_rfl)
    | succ r hr ih =>
      rw [show b-(r+1) = b-r-1 by omega]
      exact (ih (by omega)).previous (n := b-r) hs (by omega) (by omega)
        (hfront (b-r) (by omega) (by omega))
  exact iff_of_true (propagate l hbig.le hl₂) (hout hbig.le)

end CoordinateLaws.Optimal
