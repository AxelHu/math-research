import DistinctPressure.PressureTarget
import DistinctPressure.DefectInfimum

/-! From a pressure surplus to a contradiction. The only packet inputs
are the stationary information upper bound, the number of free marked
slots, and the separate reading and loss estimates. -/

noncomputable section
namespace DistinctPressure.Defect
open Pressure

variable {α ι : Type*} [Monoid α] {S : System α}
  {D b : ℝ} {pack : ι → Packet} {p : ℕ → α → ℝ}

/-- A fixed target law has arbitrarily large successful lengths on which
the separate analytic estimates hold. The required length may depend on
the chosen packet, threshold and tolerance. No comparison of defects
or bound on their infimum is assumed. -/
def CanRead (S : System α) (D b : ℝ) (pack : ι → Packet) (p : ℕ → α → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ i : ι, ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
    ∃ (n : ℕ) (j : ι) (x : Reading), N ≤ n ∧
      (pack j).slots = (pack i).copies b n * (pack i).slots ∧
      Bounds x (pack i) (pack j) n ((pack i).copies b n) D
        (entropy (S.maps n) (p n)) (meanLoss (S.maps n) (p n) S.scale)
        (-bits S.lo) θ θ θ ∧ x.error ≤ τ * n

theorem alphabet_nonneg (S : System α) : 0 ≤ bits S.letters.card := by
  have h : (1 : ℝ) ≤ S.letters.card := by exact_mod_cast S.nonempty.card_pos
  exact (bits_one.symm.le.trans (bits_le zero_lt_one h))

/-- An explicit old-to-new packet improvement at any fixed positive
target surplus g. This theorem derives the descent from the raw tests. -/
theorem improvement {g : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1) (hb : 0 < b)
    (hp : ∀ n, S.Target n (p n)) (hg : 0 < g)
    (hgain : ∀ n : ℕ, 0 < n → g * n ≤ entropy (S.maps n) (p n) -
      D * meanLoss (S.maps n) (p n) S.scale)
    (hread : CanRead S D b pack p) (i : ι) :
    ∃ (n : ℕ) (j : ι), (pack i).slots ≤ n ∧
      b * n ≤ (pack j).slots ∧ ((pack j).slots : ℝ) ≤ (b + 1) * n ∧
      (pack j).defect D ≤ (pack i).copies b n * (pack i).defect D - g * n / 2 ∧
      (pack j).perSlot D ≤ (pack i).perSlot D - g / (2 * (b+1)) := by
  have hK := neg_nonneg.mpr S.bits_lo_neg.le
  obtain ⟨θ, hθ, hθ1, hbudget⟩ := small_budget hK (alphabet_nonneg S) hg
  obtain ⟨n, j, x, hn, hslots, h, herr⟩ :=
    hread θ hθ hθ1 i (g/30) (by positivity) (pack i).slots
  have hn' := (pack i).slots_pos.trans_le hn
  have hdrop := h.defect_drop hD hD1 hK hθ.le hθ.le hθ1.le (hp n).entropy_upper
    (hgain n hn') hbudget herr
  refine ⟨n, j, hn, ?_, ?_, hdrop, Packet.normalize hb.le hg hn hslots hdrop⟩
  · rw [hslots]
    exact (pack i).enough_slots b n
  · rw [hslots]
    exact (pack i).slots_upper hb.le hn

/-- One nearly minimizing old law rules out a positive pressure.
The test hypothesis is needed only for the canonical Gibbs sequence. -/
theorem pressure_nonpos [Nonempty ι] (hD : 0 ≤ D) (hD1 : D ≤ 1) (hb : 0 < b)
    (hinfo : ∀ i, (pack i).information ≤ D * (pack i).lyapunov)
    (hread : CanRead S D b pack (S.law D)) : S.pressure D ≤ 0 := by
  by_contra! hg
  have hd : 0 < S.pressure D / (2 * (b+1)) := by positivity
  obtain ⟨i, hi⟩ := near_minimum pack hinfo hd
  obtain ⟨_, j, _, _, _, _, h⟩ := improvement hD hD1 hb (S.law_admissible hD hD1)
    hg (fun _ hn => S.law_gain hD hn) hread i
  exact (hi j).not_ge h

/-- The single-segment alternative. Its information and length bounds are
separate. No marked slots are required. -/
def SingleRead (S : System α) (D : ℝ) (p : ℕ → α → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ τ : ℝ, 0 < τ →
    ∃ (n : ℕ) (I χ : ℝ), 0 < n ∧ I ≤ D * χ ∧
      entropy (S.maps n) (p n) - θ * n - τ * n ≤ I ∧
      χ ≤ meanLoss (S.maps n) (p n) S.scale + 3 * θ * n * (-bits S.lo) + τ * n

theorem pressure_nonpos_single (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hread : SingleRead S D (S.law D)) : S.pressure D ≤ 0 := by
  by_contra! hg
  have hK := neg_nonneg.mpr S.bits_lo_neg.le
  obtain ⟨θ, hθ, hθ1, hb⟩ := small_budget hK (le_refl (0 : ℝ)) hg
  obtain ⟨n, I, χ, hn, hi, hlow, hcost⟩ :=
    hread θ hθ hθ1 (S.pressure D / 30) (by positivity)
  have hgain := S.law_gain hD hn
  have hupper := mul_le_mul_of_nonneg_left hcost hD
  have hrest : D * (3 * θ * n * (-bits S.lo) + S.pressure D / 30 * n) ≤
      3 * θ * n * (-bits S.lo) + S.pressure D / 30 * n :=
    mul_le_of_le_one_left (by positivity) hD1
  have hbudget := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)
  have hp : 0 < S.pressure D * n := mul_pos hg (Nat.cast_pos.mpr hn)
  have ht : 0 ≤ θ * (n : ℝ) := by positivity
  have he := mul_nonneg ht hK
  linarith only [hgain, hi, hlow, hupper, hrest, hbudget, hp, ht, he]

/-- The pressure part of the lower dimension bound. Both branches include
their finite-length choice of Gibbs targets, with coefficients in bits. -/
theorem lower_bound [Nonempty ι] {s₀ : ℝ} (hroot : S.pressure s₀ = 0)
    (hD : 0 ≤ D)
    (hcase : D < 1 → SingleRead S D (S.law D) ∨
      ∃ b > 0, (∀ i, (pack i).information ≤ D * (pack i).lyapunov) ∧
        CanRead S D b pack (S.law D)) :
    min 1 s₀ ≤ D := by
  by_contra! h
  obtain ⟨hD1, hlt⟩ := lt_min_iff.mp h
  have hg := S.pressure_pos_below hroot hD hlt
  rcases hcase hD1 with h | ⟨b, hb, hinfo, h⟩
  · exact hg.not_ge (pressure_nonpos_single hD hD1.le h)
  · exact hg.not_ge (pressure_nonpos hD hD1.le hb hinfo h)

end DistinctPressure.Defect
