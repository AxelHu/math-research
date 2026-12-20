import DistinctPressure.ShiftSum

/-!
# A finite mesh for nearly lossless observation

The coordinate is the logarithm of the resolution exponent. Moving by
s indices doubles it exactly. The extra index absorbs both observation
margins, independently of the starting point.
-/

noncomputable section

namespace DistinctPressure.Scale

open Finset

theorem choose_stride {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ (1 + ε) * (s + 1 : ℝ) ≤ s * (1 + 2 * ε) := by
  obtain ⟨s, hs⟩ := exists_nat_gt ((1 + ε) / ε)
  have hp : (0 : ℝ) < s := lt_trans (by positivity) hs
  have hm := (div_lt_iff₀ hε).mp hs
  exact ⟨s, by exact_mod_cast hp, by linarith only [hm]⟩

theorem choose_ratio {s : ℕ} (hs : 0 < s) :
    ∃ q : ℝ, 1 < q ∧ q ^ s = 2 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨(2 : ℝ) ^ (1 / (s : ℝ)), Real.one_lt_rpow (by norm_num) (by positivity), ?_⟩
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    div_mul_cancel₀ _ hs'.ne', Real.rpow_one]

theorem choose_margin {q : ℝ} (hq : 1 < q) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 / 20 ∧ 2 + 6 * ζ ≤ 2 * q * (1 - ζ) := by
  have hp : 0 < 6 + 2 * q := by linarith
  let ζ := min (1 / 40) ((2 * q - 2) / (6 + 2 * q))
  have hz : 0 < ζ := lt_min (by norm_num) (div_pos (by linarith) hp)
  have hb : ζ < 1 / 20 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu : ζ ≤ (2 * q - 2) / (6 + 2 * q) := min_le_right _ _
  exact ⟨ζ, hz, hb, by linarith only [(le_div_iff₀ hp).mp hu]⟩

def mesh (h q : ℝ) (i : ℕ) : ℝ := h * q ^ i

theorem mesh_mono {h q : ℝ} (hh : 0 < h) (hq : 1 < q) :
    Monotone (mesh h q) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hij) hh.le

theorem mesh_lower {h q : ℝ} (hh : 0 < h) (hq : 1 < q) (i : ℕ) :
    h ≤ mesh h q i := by
  simpa [mesh] using mesh_mono hh hq (Nat.zero_le i)

theorem mesh_double {q : ℝ} {s : ℕ} (hqs : q ^ s = 2) (h : ℝ) (i : ℕ) :
    mesh h q (i + s) = 2 * mesh h q i := by
  unfold mesh
  rw [pow_add, hqs]
  ring

theorem mesh_price {q : ℝ} {s : ℕ} (hqs : q ^ s = 2) (h C : ℝ) (i : ℕ) :
    C / mesh h q (i + s) ^ 2 = (C / mesh h q i ^ 2) / 4 := by
  rw [mesh_double hqs, mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem mesh_overlap {h q ζ : ℝ} {s : ℕ} (hh : 0 < h) (hq : 1 < q)
    (hqs : q ^ s = 2) (hm : 2 + 6 * ζ ≤ 2 * q * (1 - ζ)) (i : ℕ) :
    (2 + 6 * ζ) * mesh h q i ≤ (1 - ζ) * mesh h q (i + (s + 1)) := by
  have hm' := mul_le_mul_of_nonneg_right hm (hh.le.trans (mesh_lower hh hq i))
  rw [← Nat.add_assoc, show mesh h q (i + s + 1) = mesh h q (i + s) * q by
    rw [mesh, mesh, pow_succ, mul_assoc], mesh_double hqs]
  linarith only [hm']

theorem mesh_large {h q : ℝ} (hh : 0 < h) (hq : 1 < q) (t : ℝ) :
    ∃ p : ℕ, ∀ i, t ≤ mesh h q (p + i) := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (t / h) hq
  refine ⟨p, fun i => le_trans ?_ (mesh_mono hh hq (Nat.le_add_right p i))⟩
  rw [mesh, mul_comm]
  exact ((div_lt_iff₀ hh).mp hp).le

end DistinctPressure.Scale
