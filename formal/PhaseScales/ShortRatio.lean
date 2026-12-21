import PhaseScales.Reduction
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-!
# A short norm nonresidue

A line of any specified slope contains a nonzero integer representative
with both coordinates small. Applying this to a line on which the norm is
a nonresidue gives a bound for the radius of a residue-only box.
-/

namespace PhaseScales

variable {p B : ℕ} [Fact p.Prime]

private theorem ratio_nonsquare {t : ZMod p} (ht : t ^ 2 = 2)
    (hF : ringChar (ZMod p) ≠ 2) :
    ∃ r : ZMod p, quadraticChar (ZMod p) (r ^ 2 - 2) = -1 := by
  obtain ⟨s, hs⟩ := quadraticChar_exists_neg_one hF
  have h₁ : s ≠ 1 := by
    rintro rfl
    rw [map_one] at hs
    omega
  have ht₀ : t ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide)] at ht
    exact Ring.two_ne_zero hF ht.symm
  have h₂ := sub_ne_zero.mpr h₁
  refine ⟨t * (s + 1) / (s - 1), ?_⟩
  have he : (t * (s + 1) / (s - 1)) ^ 2 - 2 = (2 * t / (s - 1)) ^ 2 * s := by
    field_simp
    rw [ht]
    ring
  rw [he, map_mul, quadraticChar_sq_one'
    (div_ne_zero (mul_ne_zero (Ring.two_ne_zero hF) ht₀) h₂), one_mul, hs]

private theorem short_ratio (r : ZMod p) (hp : p < (B + 1) ^ 2) (hb : B < p) :
    ∃ a b : ℤ, a.natAbs ≤ B ∧ b.natAbs ≤ B ∧ (b : ZMod p) ≠ 0 ∧
      (a : ZMod p) = (b : ZMod p) * r := by
  let g : Fin (B + 1) × Fin (B + 1) → ZMod p :=
    fun x => (x.1.val : ZMod p) - x.2.val * r
  have hc : Fintype.card (ZMod p) < Fintype.card (Fin (B + 1) × Fin (B + 1)) := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using hp
  obtain ⟨⟨x, y⟩, ⟨u, v⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  let a := (x.val : ℤ) - u.val
  let b := (y.val : ℤ) - v.val
  have ha : a.natAbs ≤ B := by unfold a; omega
  have hb' : b.natAbs ≤ B := by unfold b; omega
  have h : (a : ZMod p) = (b : ZMod p) * r := by
    simp only [g] at he
    unfold a b
    push_cast
    rw [sub_mul]
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    ring
  refine ⟨a, b, ha, hb', ?_, h⟩
  intro hz
  have haz : (a : ZMod p) = 0 := by rw [h, hz, zero_mul]
  have ha' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp haz) (by simpa using ha.trans_lt hb)
  have hb'' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) (by simpa using hb'.trans_lt hb)
  unfold a at ha'
  unfold b at hb''
  exact hne (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))

/-- A box with no norm nonresidue already implies the prime-size
hypothesis required for the rank transfer. -/
theorem NormBox.succ_sq_le {t : ZMod p} (ht : t ^ 2 = 2)
    (hF : ringChar (ZMod p) ≠ 2) (h : NormBox p B) : (B + 1) ^ 2 ≤ p := by
  by_contra! hp
  let m := min B (p - 1)
  have hp₁ : 1 < p := Nat.Prime.one_lt (Fact.out : Nat.Prime p)
  have hm : m < p := by unfold m; omega
  have hm' : p < (m + 1) ^ 2 := by
    unfold m
    rcases le_total B (p - 1) with hle | hle
    · rw [min_eq_left hle]
      exact hp
    · rw [min_eq_right hle, Nat.sub_add_cancel hp₁.le]
      nlinarith
  obtain ⟨r, hr⟩ := ratio_nonsquare ht hF
  obtain ⟨a, b, ha, hb, hb₀, he⟩ := short_ratio r hm' hm
  apply h a b (ha.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  have he' : (↑(a ^ 2 - 2 * b ^ 2 : ℤ) : ZMod p) = (b : ZMod p) ^ 2 * (r ^ 2 - 2) := by
    push_cast
    rw [he]
    ring
  rw [he', map_mul, quadraticChar_sq_one' hb₀, hr, one_mul]

theorem NormBox.sq_lt {t : ZMod p} (ht : t ^ 2 = 2)
    (hF : ringChar (ZMod p) ≠ 2) (h : NormBox p B) : B ^ 2 < p := by
  apply lt_of_lt_of_le _ (h.succ_sq_le ht hF)
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)

end PhaseScales
