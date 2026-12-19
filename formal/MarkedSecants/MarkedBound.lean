import MarkedSecants.Primitive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! The sharp inequality needed to compare the degree on a test curve
with the number of distinct marks. Degrees of bundles may be negative. -/
namespace MarkedSecants

variable {G a δ v : ℕ}

theorem small_gcd (ha : 0 < a) (hG : 4*a+7 ≤ G) :
    2*G.gcd (2*a) < G-a-1 := by
  let g := G.gcd (2*a)
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  change 2*g < G-a-1
  by_cases h : g ≤ a
  · omega
  have hg : g = 2*a := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right G (2*a)
    change 2*a = g*k at hk
    have : k < 2 := by
      by_contra! h'
      have := Nat.mul_le_mul_left g h'
      omega
    interval_cases k <;> simp at hk <;> omega
  obtain ⟨l, hl⟩ := Nat.gcd_dvd_left G (2*a)
  change G = g*l at hl
  have h : 3 ≤ l := by
    by_contra! lt
    have := Nat.mul_le_mul_left g (show l ≤ 2 by omega)
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem period_cost (ha : 0 < a) (hG : 4*a+7 ≤ G) :
    2 * G * (G-2*a-1) < period G a * (G-a-1) := by
  have pos : 0 < G := by omega
  have hg := Nat.gcd_pos_of_pos_left (2*a) pos
  have step : 0 < period G a :=
    Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) hg)
  have eq : period G a * G.gcd (2*a) = (G-2*a-1) * G := by
    rw [period, mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  calc
    _ = 2 * (period G a * G.gcd (2*a)) := by rw [eq]; ring
    _ = period G a * (2 * G.gcd (2*a)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (small_gcd ha hG) step

theorem distinct_marks {m : ℤ} (ha : 0 < a) (hG : 4*a+7 ≤ G)
    (hd : 0 < δ) (hc : δ ∣ G.choose a) (he : δ ∣ alpha G a)
    (pairs : δ * v = (a+1) * completions G a)
    (bd : m * ((G : ℤ)-a-1) ≤ (2*G-2+2*(G-(a : ℤ))) * (G-2*(a : ℤ)-1)) :
    period G a ∣ v ∧ m - 2*(G-2*(a : ℤ)-1) < v := by
  obtain ⟨_, dv, le⟩ := mark_bound ha (by omega) hd hc he pairs
  refine ⟨dv, ?_⟩
  have lt := (period_cost ha hG).trans_le (Nat.mul_le_mul_right _ le)
  have key : 2*(G : ℤ)*(G-2*(a : ℤ)-1) < (v : ℤ)*(G-a-1) := by
    have h : ((2 * G * (G-2*a-1) : ℕ) : ℤ) < ((v * (G-a-1) : ℕ) : ℤ) := by exact_mod_cast lt
    push_cast [Nat.cast_sub (show 1 ≤ G-2*a by omega), Nat.cast_sub (show 2*a ≤ G by omega),
      Nat.cast_sub (show 1 ≤ G-a by omega), Nat.cast_sub (show a ≤ G by omega)] at h
    exact h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (G : ℤ)-a-1 by omega)
  linarith only [bd, key]

end MarkedSecants
