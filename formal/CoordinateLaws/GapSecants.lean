import CoordinateLaws.CapWindow
import CoordinateLaws.GapPenalty

/-! Use the turning-point expansion at all of the last L positions.
Only the earlier unit secants and the secants crossing the next gap
require additional bounds. The expansion supplies the left comparisons
inside the last L positions as well as all right comparisons up to b. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical

def gapDelta (S H : ℕ → ℝ) (b l j : ℕ) : ℝ :=
  secant S H (b-l) (b-l+j) - secant S H (b-l-1) (b-l)

def unitSecant (S H : ℕ → ℝ) (n : ℕ) := secant S H (n-1) n

variable {S H : ℕ → ℝ} {n i k b l L m : ℕ} {d ε u : ℝ}

theorem secant_le_of_units (hs : StrictMonoOn S (Icc 1 m : Set ℕ))
    (hi : 1 ≤ i) (hik : i < k) (hk : k ≤ m)
    (h : ∀ n, i < n → n ≤ k → unitSecant S H n ≤ u) :
    secant S H i k ≤ u := by
  have chain (n : ℕ) (hin : i ≤ n) (hnk : n ≤ k) :
      H i + u * S i ≤ H n + u * S n := by
    induction n, hin using Nat.le_induction with
    | base => exact le_rfl
    | succ n hin ih =>
      have hstep := h (n+1) (by omega) hnk
      have hlt := hs (show n ∈ Icc 1 m from mem_Icc.mpr ⟨by omega, by omega⟩)
        (show n + 1 ∈ Icc 1 m from mem_Icc.mpr ⟨by omega, by omega⟩) (Nat.lt_succ_self n)
      rw [unitSecant, Nat.add_sub_cancel, secant, div_le_iff₀ (sub_pos.mpr hlt)] at hstep
      linarith only [ih (by omega),hstep]
  have hlt := hs (show i ∈ Icc 1 m from mem_Icc.mpr ⟨hi,by omega⟩)
    (show k ∈ Icc 1 m from mem_Icc.mpr ⟨by omega,hk⟩) hik
  rw [secant, div_le_iff₀ (sub_pos.mpr hlt)]
  linarith only [chain k hik.le le_rfl]

theorem GapFit.earlier (h : GapFit (gapDelta S H b) L d ε) (he : ε ≤ 1 / 6)
    (hl : l ∈ Icc 1 L) (hD : 0 < gapDelta S H b l l) (hb : L + 2 ≤ b)
    (hn : b - L ≤ n) (hn' : n < b - l) :
    unitSecant S H n < unitSecant S H (n+1) := by
  have h₀ := (mem_Icc.mp hl).1
  have hj : b - n ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
  have hu : (1 : ℕ) ∈ Icc 1 (b-n) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hlt : (l : ℝ) + 1 ≤ ((b-n : ℕ) : ℝ) := by
    exact_mod_cast (show l+1 ≤ b-n by omega)
  have hp : 0 < gapDelta S H b (b-n) 1 := by
    by_contra! hnp
    have h₁ := h.nonpos hj hu hnp
    rw [Nat.cast_one] at h₁
    linarith only [he, h.pos hl hD, hlt, h₁, Nat.cast_nonneg (α := ℝ) l]
  rw [gapDelta, show b-(b-n) = n by omega, sub_pos] at hp
  simpa only [unitSecant, Nat.add_sub_cancel] using hp

theorem GapFit.last_unit (h : GapFit (gapDelta S H b) L d ε) (he : ε ≤ 1 / 6)
    (hl : l ∈ Icc 1 L) (hD : 0 < gapDelta S H b l l) (hb : L + 2 ≤ b)
    (hn : b - L ≤ n) (hn' : n ≤ b - l) :
    unitSecant S H n ≤ unitSecant S H (b-l) := by
  have chain (k : ℕ) (hnk : n ≤ k) (hk : k ≤ b-l) :
      unitSecant S H n ≤ unitSecant S H k := by
    induction k, hnk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hnk ih =>
      exact (ih (by omega)).trans (h.earlier he hl hD hb (hn.trans hnk) hk).le
  exact chain _ hn' le_rfl

theorem GapFit.separated_iff (h : GapFit (gapDelta S H b) L d ε) (he : ε ≤ 1 / 6)
    (hl : l ∈ Icc 1 L) (hb : L + 2 ≤ b) (hm : b ≤ m)
    (hs : StrictMonoOn S (Icc 1 m : Set ℕ))
    (hzero : 0 ≤ unitSecant S H (b-L))
    (hleft : ∀ n, 2 ≤ n → n ≤ b-L → unitSecant S H n ≤ unitSecant S H (b-L))
    (hright : ∀ j, b < j → j ≤ m → unitSecant S H (b-l) < secant S H (b-l) j) :
    Separated (Icc 1 m) S H (b-l) ↔ secant S H (b-l-1) (b-l) < secant S H (b-l) b := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hl
  constructor
  · intro hc
    exact (hc b (mem_Icc.mpr ⟨by omega,hm⟩) (by omega)).2 (b-l-1)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
  intro hp
  have hD : 0 < gapDelta S H b l l := by
    rw [gapDelta, Nat.sub_add_cancel (by omega : l ≤ b), sub_pos]
    exact hp
  have hbase := h.last_unit he hl hD hb (le_refl (b-L)) (by omega)
  intro j hj hkj
  have hjm := (mem_Icc.mp hj).2
  have hu : unitSecant S H (b-l) < secant S H (b-l) j := by
    rcases le_or_gt j b with hj' | hj'
    · have hh := (h.last_test he hl).mpr hD (j-(b-l)) (mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [gapDelta, Nat.add_sub_of_le hkj.le, sub_pos] at hh
      exact hh
    exact hright j hj' hjm
  refine ⟨(hzero.trans hbase).trans_lt hu, ?_⟩
  intro i hi hik
  have hi' := (mem_Icc.mp hi).1
  refine lt_of_le_of_lt (secant_le_of_units hs hi' hik (by omega) ?_) hu
  intro n hin hnk
  rcases le_total n (b-L) with hn | hn
  · exact (hleft n (by omega) hn).trans hbase
  exact h.last_unit he hl hD hb hn hnk

end CoordinateLaws.Optimal
