module
public import CommutingLifts.FlagEnvelope

/-!
# The exact maximum by an extremal two-row tail
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Flags

/-- A padded two-row tail, removing the last zero when necessary. -/
def twoRows (a b : ℕ) : List ℕ := if b = 0 then [a] else [a,b]

theorem two_rows_valid {d a b : ℕ} (ha : 0 < a) (had : a ≤ d) (hb : b ≤ a) :
    Tail d (a+b) (twoRows a b) := by
  unfold twoRows
  split <;> simp only [Tail] <;> omega

theorem two_rows_exact {d a b : ℕ} (had : a ≤ d) (hb : b ≤ a) :
    2 * correction d (twoRows a b) =
       (d - 1 : ℤ) * ((a+b : ℕ) - d : ℤ) +
       (a - b : ℤ) * ((d : ℤ) - (a - b : ℤ)) := by
  have h : correction d (twoRows a b) = correction d [a,b] := by
    unfold twoRows
    split
    · subst b
      simp [correction]
    · rfl
  have h1 := two_pairs (d-a)
  have h2 := two_pairs (a-b)
  rw [Nat.cast_sub had] at h1
  rw [Nat.cast_sub hb] at h2
  rw [h]
  simp only [correction, Nat.cast_add]
  linarith only [h1, h2, two_pairs a, two_pairs b]

theorem balanced_rows {v d : ℕ} (hd : 1 ≤ d) (h1 : d ≤ 2*v) (h2 : 2*v ≤ 3*d+2) :
    ∃ a b : ℕ, v = a+b ∧ 0 < a ∧ a ≤ d ∧ b ≤ a ∧
      -1 ≤ (d : ℤ) - 2 * (a - b : ℤ) ∧ (d : ℤ) - 2 * (a - b : ℤ) ≤ 2 := by
  let b := (2*v-d+2)/4
  refine ⟨v-b, b, ?_⟩
  unfold b
  omega

/-- The error at a two-row witness is the square of its parity imbalance. -/
theorem witness {n d : ℕ} (h : Band n d) (hd : 1 ≤ d) :
    ∃ p, Profile n p ∧ envelope n d - 12 ≤ 24 * score n p ∧
      24 * score n p ≤ envelope n d := by
  obtain ⟨hn, h1, h2⟩ := band_tail h
  obtain ⟨a, b, hab, ha, had, hb, hlo, hhi⟩ := balanced_rows hd h1 h2
  have he := envelope_identity (show n = triangle d + (a+b) by omega) (a - b : ℤ)
  have ht := two_rows_exact had hb
  have hdif : ((d : ℤ) - 2 * (a - b : ℤ))^2 ≤ 4 := by nlinarith
  refine ⟨(d, twoRows a b), ⟨hd, hn, ?_⟩, ?_, ?_⟩
  · simpa only [hab] using (two_rows_valid ha had hb)
  · simp only [score]
    linarith only [he, ht, hdif]
  · simp only [score]
    linarith only [he, ht, sq_nonneg ((d : ℤ) - 2 * (a - b : ℤ))]

/-- Put s = floor(sqrt(2n+1)). This is floor((12sn-(s²-1)(2s+3))/24). -/
def closed (n : ℕ) : ℤ := envelope n (center n) / 24

/-- Exact maximum over all positive local Hilbert function profiles of any length. -/
theorem closed_optimum (n : ℕ) (pos : 0 < n) : Optimum n (closed n) := by
  by_cases hn : n = 1
  · subst n
    apply (check_iff ..).mp
    decide +kernel
  have h := center_band n
  have hd : 1 ≤ center n := by
    have h2 : 2 ≤ (2*n+1).sqrt := Nat.le_sqrt.mpr (by omega)
    unfold center
    omega
  obtain ⟨p, hp, hlo, hhi⟩ := witness h hd
  have hval : score n p = closed n := by unfold closed; omega
  refine ⟨?_, p, hp, hval⟩
  intro q hq
  have h1 := profile_bound hq
  have h2 := near_maximum h q.1
  omega

theorem closed_formula (n : ℕ) :
    closed n = (12 * ((2*n+1).sqrt : ℤ) * n -
      (((2*n+1).sqrt : ℤ)^2 - 1) * (2*((2*n+1).sqrt : ℤ) + 3)) / 24 := by
  have hp : 1 ≤ (2*n+1).sqrt := Nat.le_sqrt.mpr (by omega)
  unfold closed envelope center
  rw [Nat.cast_sub hp]
  push_cast
  congr 1
  ring

end Flags

end
end CommutingLifts
