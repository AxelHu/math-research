import PhaseScales.ShortRatio
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Sqrt

/-!
# Least radius of a box containing a norm nonresidue

For an odd prime at which two is a square the set defining the infimum
is nonempty. Its least element is between one and the integer square root.
-/

namespace PhaseScales

variable {p B : ℕ} [Fact p.Prime] {t : ZMod p}

noncomputable def normRadius (p : ℕ) [Fact p.Prime] : ℕ :=
  sInf {n : ℕ | ¬ NormBox p n}

theorem NormBox.mono {A : ℕ} (h : NormBox p B) (ha : A ≤ B) : NormBox p A :=
  fun a b h₁ h₂ => h a b (h₁.trans ha) (h₂.trans ha)

theorem not_box_sqrt (ht : t ^ 2 = 2) (hF : p ≠ 2) : ¬ NormBox p (Nat.sqrt p) := by
  intro hb
  have h := hb.succ_sq_le ht (by rwa [ZMod.ringChar_zmod_n])
  exact (Nat.lt_succ_sqrt' p).not_ge h

theorem normRadius_le_sqrt (ht : t ^ 2 = 2) (hF : p ≠ 2) :
    normRadius p ≤ Nat.sqrt p :=
  Nat.sInf_le (s := {n : ℕ | ¬ NormBox p n}) (not_box_sqrt ht hF)

theorem not_box_radius (ht : t ^ 2 = 2) (hF : p ≠ 2) :
    ¬ NormBox p (normRadius p) :=
  Nat.sInf_mem (s := {n : ℕ | ¬ NormBox p n}) ⟨Nat.sqrt p, not_box_sqrt ht hF⟩

theorem normBox_iff_lt_radius (ht : t ^ 2 = 2) (hF : p ≠ 2) :
    NormBox p B ↔ B < normRadius p := by
  constructor
  · intro hb
    exact lt_of_not_ge fun hle => not_box_radius ht hF (hb.mono hle)
  · intro h
    by_contra he
    exact h.not_ge (Nat.sInf_le (s := {n : ℕ | ¬ NormBox p n}) he)

theorem normRadius_pos (ht : t ^ 2 = 2) (hF : p ≠ 2) : 0 < normRadius p := by
  apply (normBox_iff_lt_radius ht hF).mp
  intro a b ha hb
  have ha' : a = 0 := by omega
  have hb' : b = 0 := by omega
  simp [ha', hb']

theorem normRadius_witness (ht : t ^ 2 = 2) (hF : p ≠ 2) :
    ∃ a b : ℤ, max a.natAbs b.natAbs = normRadius p ∧
      quadraticChar (ZMod p) (↑(a ^ 2 - 2 * b ^ 2 : ℤ)) = -1 := by
  have h := not_box_radius ht hF
  unfold NormBox at h
  push Not at h
  obtain ⟨a, b, ha, hb, he⟩ := h
  refine ⟨a, b, le_antisymm (max_le ha hb) ?_, he⟩
  apply Nat.sInf_le (s := {n : ℕ | ¬ NormBox p n})
  exact fun h' => h' a b (le_max_left _ _) (le_max_right _ _) he

end PhaseScales
