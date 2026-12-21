import TrigonometricGaps.MellinSeed
import TrigonometricGaps.OrderedExchange
import TrigonometricGaps.SymmetricGrid

/-!
# Opposite pairs for arbitrary positive real frequencies

Any common upper bound L for all opposite sums gives m/L. A single
strict pair produces strict positivity even at both endpoints.
-/

noncomputable section
open Real Set MeasureTheory
open TrigonometricGaps.Exchange

namespace TrigonometricGaps.Pairs

variable {m : ℕ} {a : Fin m → ℝ} {L : ℝ}

/-- Angular frequencies in the coordinate t = Lx. -/
def scaled (L : ℝ) (a : Fin m → ℝ) (i : Fin m) : ℝ := 2 * π * a i / L

private theorem scale_mono (hL : 0 < L) (ha : StrictMono a) : StrictMono (scaled L a) :=
  fun _ _ hij => div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (ha hij) (by positivity)) hL

private theorem scale_pos (hL : 0 < L) (hp : ∀ i, 0 < a i) (i : Fin m) :
    0 < scaled L a i := by
  have hi := hp i
  unfold scaled
  positivity

private theorem scale_lt (hL : 0 < L) {s : ℝ} (hs : s < L) :
    2 * π * s / L < 2 * π :=
  (div_lt_iff₀ hL).mpr (mul_lt_mul_of_pos_left hs (by positivity))

variable [NeZero m]

private theorem scaled_set (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hs : ∀ i, a i + a i.rev = L) :
    ∃ B : Finset ℝ, Mellin.Symmetric B ∧ B.card = m ∧
      (B : Set ℝ) = range (scaled L a) := by
  have hL := SymmetricGrid.period_pos hp hs
  have hlt := SymmetricGrid.below_period hp hs
  let B := Finset.univ.image (scaled L a)
  have he : (B : Set ℝ) = range (scaled L a) := by simp [B]
  have hcard : B.card = m := by
    unfold B
    rw [Finset.card_image_of_injective _ (scale_mono hL ha).injective]
    simp
  refine ⟨B, ⟨Finset.card_pos.mp (by rw [hcard]; exact NeZero.pos _), ?_, ?_⟩, hcard, he⟩
  · intro s h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨scale_pos hL hp i, scale_lt hL (hlt i)⟩
  · intro s h
    change 2*π-s ∈ (B : Set ℝ)
    rw [he]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    refine ⟨i.rev, ?_⟩
    unfold scaled
    rw [show a i.rev = L - a i by linarith [hs i]]
    field_simp

/-- The nonnegative test, obtained from the Mellin identity. -/
theorem contact (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hs : ∀ i, a i + a i.rev = L) :
    SymmetricGrid.Contact L a := by
  obtain ⟨B,hB,hc,he⟩ := scaled_set ha hp hs
  have hb := hB.band
  rw [he] at hb
  have hn : ∀ x ∈ Icc (-(B.card : ℝ)/2) ((B.card : ℝ)/2), 0 ≤ (Mellin.seed B x).re := by
    intro x hx
    rw [neg_div] at hx
    exact hB.seed_nonneg hx
  have hz : ∀ x ∈ Icc (-(B.card : ℝ)/2) ((B.card : ℝ)/2), (Mellin.seed B x).re = 0 →
      ∃ l : Fin (B.card+1), x = (l.val : ℝ) - (B.card : ℝ)/2 := by
    intro x hx hx0
    rw [neg_div] at hx
    exact hB.seed_node hx hx0
  rw [hc] at hn hz
  exact ⟨Mellin.seed B, hb, hn, hz⟩

private theorem strict_bound (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hle : ∀ i, a i + a i.rev ≤ L) (hlt : ∃ i, a i + a i.rev < L) :
    (m : ℝ) / L < Dual.M a := by
  let c := reflected L a
  obtain ⟨hc,hac,hcL,hcs⟩ := reflected_spec ha hp hle
  have hcp : ∀ i, 0 < c i := fun i => (hp i).trans_le (hac i)
  have hL := SymmetricGrid.period_pos hcp hcs
  obtain ⟨B,hB,hcard,he⟩ := scaled_set hc hcp hcs
  have hstart := hB.realizes
  rw [he] at hstart
  have hl : ∀ i, scaled L a i ≤ scaled L c i :=
    fun i => (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hac i) (by positivity)) hL.le)
  have ht : ∃ i, scaled L a i < scaled L c i := by
    obtain ⟨i,hi⟩ := hlt
    have he' : a i < c i := by unfold c reflected; linarith
    exact ⟨i, div_lt_div_of_pos_right (mul_lt_mul_of_pos_left he' (by positivity)) hL⟩
  have hw := hstart.lower hB.half_pos (scale_mono hL ha) (scale_mono hL hc)
    (scale_pos hL hp) (fun i => scale_lt hL (hcL i)) hl ht
  obtain ⟨Q,hQ,hpos⟩ := hw.positive hB.law_ne hB.half_pos (by positivity) (Mellin.sign_abs B)
  have hh : Mellin.half B = (m : ℝ)/2 := by rw [Mellin.half, hcard]
  rw [hh, ← neg_div] at hpos
  have hm := NeZero.pos m
  have hangle := Angular.lt_M_of_strict_band hp (b := (m : ℝ)/L * π)
    (by positivity) (SymmetricGrid.scale_band hL hQ)
    (fun x hx => hpos _ (SymmetricGrid.scaled_mem hL hx))
  rwa [mul_div_cancel_right₀ _ pi_pos.ne'] at hangle

/-- The denominator can be any upper bound, in particular the maximum
of the sums in the hypothesis. -/
theorem estimate (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hle : ∀ i, a i + a i.rev ≤ L) :
    (m : ℝ)/L ≤ Dual.M a ∧
      (Dual.M a = (m : ℝ)/L ↔ (∀ i, a i + a i.rev = L) ∧ SymmetricGrid.Good L a) := by
  by_cases hs : ∀ i, a i + a i.rev = L
  · have h := SymmetricGrid.criterion ha hp hs (contact ha hp hs)
    exact ⟨h.1, fun he => ⟨hs,h.2.mp he⟩, fun hg => h.2.mpr hg.2⟩
  · have ht : ∃ i, a i + a i.rev < L := by
      obtain ⟨i,hi⟩ := not_forall.mp hs
      exact ⟨i, lt_of_le_of_ne (hle i) hi⟩
    have hu := strict_bound ha hp hle ht
    exact ⟨hu.le, fun he => False.elim (hu.ne' he), fun h => False.elim (hs h.1)⟩

end TrigonometricGaps.Pairs
