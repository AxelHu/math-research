import TerminalDensity.Return
import Mathlib.Tactic.FieldSimp

/-! Locate the equal-dimensional threshold without fixing the parity
of the ambient dimension. The final statement only assumes a rank path. -/

noncomputable section
namespace TerminalDensity.Ranks

def equalPoint (d : ℕ) : ℝ := d/2 + 1/(2*((d/2 : ℕ) + 2 : ℝ))

theorem equal_bounds {d : ℕ} (hd : 3 ≤ d) :
    2 ≤ d/2+1 ∧ d/2+1 ≤ d-1 ∧
    ((d/2 : ℕ) : ℝ) < equalPoint d ∧ equalPoint d < ((d/2 : ℕ) : ℝ) + 1 ∧
    (d : ℝ) < 2*equalPoint d := by
  have hlo : (2 : ℝ) * ((d/2 : ℕ) : ℝ) ≤ d := by exact_mod_cast (show 2*(d/2) ≤ d by omega)
  have hhi : (d : ℝ) ≤ 2 * ((d/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show d ≤ 2*(d/2) + 1 by omega)
  have hden : 2 < 2 * (((d/2 : ℕ) : ℝ)+2) := by linarith [Nat.cast_nonneg (α := ℝ) (d/2)]
  have hp : 0 < 1/(2*((d/2 : ℕ) + 2 : ℝ)) :=
    div_pos one_pos (by linarith)
  have hq : 1/(2*((d/2 : ℕ) + 2 : ℝ)) < 1/2 :=
    one_div_lt_one_div_of_lt (by norm_num) hden
  unfold equalPoint
  exact ⟨by omega, by omega, by linarith, by linarith, by linarith⟩

theorem equal_rank {s : Ranks} {d : ℕ} (hd : 3 ≤ d) (hq : s.q = equalPoint d) :
    s.k = d/2+1 := by
  obtain ⟨_, _, hlo, hhi, _⟩ := equal_bounds hd
  have ha : ((d/2 : ℕ) : ℝ) < s.k := by linarith [s.qhi]
  have hb : (s.k : ℝ) < ((d/2 : ℕ) : ℝ) + 2 := by linarith [s.qlo]
  have ha' : d/2 < s.k := by exact_mod_cast ha
  have hb' : s.k < d/2 + 2 := by exact_mod_cast hb
  omega

theorem equal_test {s : Ranks} {d : ℕ} (hd : 3 ≤ d)
    (hp : s.p + 1 = d) (hq : s.q = equalPoint d) :
    s.test (equalPoint d) (equalPoint d) = 0 := by
  have he : (s.p : ℝ) + 1 = d := by exact_mod_cast hp
  have hd' : 0 < ((d/2 : ℕ) : ℝ) + 2 := by positivity
  unfold test
  rw [equal_rank hd hq, Nat.cast_add, Nat.cast_one, eq_sub_of_add_eq he]
  unfold equalPoint
  field_simp
  ring

namespace Path

theorem equal_shape {s : Ranks} {d : ℕ}
    (z : s.Path (equalPoint d) (equalPoint d)) (hd : 3 ≤ d)
    (hp : s.p + 1 = d) (hq : s.q = equalPoint d) :
    s.Tight ∧ 2*s.b = 1 ∧ 0 < s.edge ∧ s.edge < 1/2 ∧
    2*s.edge = 1 - 1/(((d/2 : ℕ) : ℝ)+2) := by
  obtain ⟨hk, _, _, _, hgt⟩ := equal_bounds hd
  have hc : (s.p : ℝ) + 1 = d := by exact_mod_cast hp
  have hf : (s.p : ℝ) < 2*s.q := by linarith
  have hj : (s.p : ℝ) + 1 < equalPoint d + equalPoint d := by linarith
  have ht := (equal_test hd hp hq).ge
  have hh := z.tight hf ht hj
  obtain ⟨hb, hm, _⟩ := z.boundary hf ht
  obtain ⟨hlo,hhi⟩ := z.positive_edge hf ht hj (by linarith) (by rwa [equal_rank hd hq])
  refine ⟨hh, hb, hlo, hhi, ?_⟩
  have hu : equalPoint d + equalPoint d - d = 1/(((d/2 : ℕ) : ℝ)+2) := by
    unfold equalPoint
    rw [div_mul_eq_div_div]
    ring
  linarith only [hu, hm, hc, hh.mass, hb]

theorem high_source_excluded {s : Ranks} {source pin : ℝ} (z : s.Path source pin)
    (ha : s.p + 2 ≤ 2*source) (hb : s.p + 1 < source + pin)
    (hq : s.q = min (min source pin) (s.p : ℝ)) : False := by
  rcases le_or_gt (2*s.q) (s.p : ℝ) with h | h
  · have hq' : s.q = pin := by
      have hp : (0 : ℝ) < s.p := by exact_mod_cast s.kp.trans s.kmax
      rw [hq] at h
      rcases min_choice (min source pin) (s.p : ℝ) with hl | hl
      · rw [hl] at h
        rw [hq, hl, min_eq_right (by
          by_contra! ht
          rw [min_eq_left ht.le] at h
          linarith)]
      rw [hl] at h
      linarith
    exact hb.not_ge (z.low_pin h hq')
  have ho := z.obstruction h.le
  unfold test at ho
  have hk : (0 : ℝ) < s.k := Nat.cast_pos.mpr s.kp
  linarith only [ho, ha, mul_pos hk (show 0 < source + pin - s.p - 1 by linarith),
    mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr z.half_time)]

end Path
end TerminalDensity.Ranks
