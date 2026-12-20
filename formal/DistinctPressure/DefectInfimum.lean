import DistinctPressure.DefectJoin
import Mathlib.Tactic.FieldSimp

/-! The number of marked slots is exact. The old packet can have any
fixed positive number of slots and the threshold for a new test length
may depend on that packet. -/

noncomputable section
namespace DistinctPressure.Defect

namespace Packet

/-- Number of independent copies of the old packet supplying at least
b times n marked slots. -/
def copies (Q : Packet) (b : ℝ) (n : ℕ) : ℕ :=
  ⌈b * (n : ℝ) / (Q.slots : ℝ)⌉₊

theorem slots_cast_pos (Q : Packet) : (0 : ℝ) < Q.slots :=
  Nat.cast_pos.mpr Q.slots_pos

theorem copies_pos (Q : Packet) {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    0 < Q.copies b n :=
  Nat.ceil_pos.mpr (div_pos (mul_pos hb (Nat.cast_pos.mpr hn)) Q.slots_cast_pos)

theorem enough_slots (Q : Packet) (b : ℝ) (n : ℕ) :
    b * (n : ℝ) ≤ ((Q.copies b n * Q.slots : ℕ) : ℝ) := by
  rw [Nat.cast_mul]
  exact (div_le_iff₀ Q.slots_cast_pos).mp (Nat.le_ceil _)

theorem slots_upper (Q : Packet) {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : Q.slots ≤ n) :
    ((Q.copies b n * Q.slots : ℕ) : ℝ) ≤ (b + 1) * n := by
  have hr := Q.slots_cast_pos
  have h := Nat.ceil_lt_add_one
    (show 0 ≤ b * (n : ℝ) / (Q.slots : ℝ) by positivity)
  have hm := mul_lt_mul_of_pos_right h hr
  rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hm
  have hnr : (Q.slots : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_mul, copies]
  linarith

/-- The normalized gain is uniform even for very long old packets.
Rounding up to a whole number of copies costs at most one old slot count. -/
theorem normalize {Q T : Packet} {D g b : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hg : 0 < g) (hn : Q.slots ≤ n)
    (hslots : T.slots = Q.copies b n * Q.slots)
    (hdrop : T.defect D ≤ Q.copies b n * Q.defect D - g * n / 2) :
    T.perSlot D ≤ Q.perSlot D - g / (2 * (b + 1)) := by
  have hsize : (T.slots : ℝ) ≤ (b+1) * n := by
    rw [hslots]
    exact Q.slots_upper hb hn
  have hcost : g / (2 * (b+1)) * T.slots ≤ g * n / 2 := by
    calc
      _ ≤ g / (2 * (b+1)) * ((b+1) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by
        have hpos : 0 < b+1 := by positivity
        field_simp
  have hscale : Q.perSlot D * T.slots = Q.copies b n * Q.defect D := by
    rw [perSlot, hslots, Nat.cast_mul]
    have hr := Q.slots_cast_pos
    field_simp
  apply (div_le_iff₀ T.slots_cast_pos).mpr
  rw [sub_mul, hscale]
  exact hdrop.trans (sub_le_sub_left hcost _)

end Packet

/-- One choice of small parameters works before choosing the old packet.
The same positive number may be used for all three error parameters. -/
theorem small_budget {K M g : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hg : 0 < g) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ 7 * θ * K + 5 * θ + 2 * θ * M ≤ g / 3 := by
  let C := 7 * K + 5 + 2 * M
  have hC : 0 < C := by unfold C; positivity
  let θ := min (1/4 : ℝ) ((g/3)/C)
  refine ⟨θ, lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  have h : θ * C ≤ g / 3 := (le_div_iff₀ hC).mp (min_le_right _ _)
  unfold C at h
  linarith only [h]

/-- One near minimizer suffices, so nothing is required uniformly of
later lengths or subsequences chosen for different old laws. -/
theorem near_minimum {ι : Type*} [Nonempty ι] (pack : ι → Packet) {D c : ℝ}
    (hinfo : ∀ i, (pack i).information ≤ D * (pack i).lyapunov) (hc : 0 < c) :
    ∃ i, ∀ j, (pack i).perSlot D - c < (pack j).perSlot D := by
  let f (i : ι) := (pack i).perSlot D
  have hbounded : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hinfo i)) (pack i).slots_cast_pos.le
  have hlt : (⨅ i, f i) < (⨅ i, f i) + c := lt_add_of_pos_right _ hc
  obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨i, fun j => ?_⟩
  exact (sub_lt_iff_lt_add.mpr hi).trans_le (ciInf_le hbounded j)

end DistinctPressure.Defect
