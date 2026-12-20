import AnalyticOverlaps.LimitRadius

/-! Separation of the observation cells at the scale required by
the finite observation lemma, and the exact scale parameters supplied
by the alternating layout. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Real Filter
open scoped Topology

def observationLevel (t : ℕ) := (t : ℝ)^((7:ℝ)/2)

lemma seven_halves {t : ℝ} (ht : 4 ≤ t) :
    t^2 + t^((7:ℝ)/2) ≤ t^4 := by
  have ht0 : 0 ≤ t := by linarith
  have hroot : √t ≤ t/2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    nlinarith
  have he : t^((7:ℝ)/2) = t^3 * √t := by
    rw [show (7:ℝ)/2 = (↑(3:ℕ) : ℝ) + 1/2 by norm_num,
        Real.rpow_add (by linarith : 0 < t), Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left hroot (show 0 ≤ t^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show 2 ≤ t^2 by nlinarith) (sq_nonneg t)
  linarith only [h₁, h₂]

lemma observation_gap {M b t : ℕ} (ht : 4 ≤ t) (hM : 0 < M) (hm : M ≤ t) (hb : b ≤ t) :
    tiny ((t : ℝ)^4) ≤ edgeRadius M b (observationLevel t) := by
  apply edge_of_slack hM
  have h₁ : (M : ℝ) * b ≤ (t : ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hm hb
  exact (add_le_add h₁ (le_refl (observationLevel t))).trans (seven_halves (by exact_mod_cast ht))

/-- The hypotheses for the finite observation lemma hold with the
same constants for every r once n is sufficiently large. -/
structure SizeOK (K M n k N t : ℕ) : Prop where
  input : 1 ≤ lengthRow n K k
  room : lengthRow n K k ≤ N
  diameter : (k : ℝ)*tiny t ≤ tiny ((t : ℝ)/2)
  gap : tiny ((t : ℝ)^4) ≤ edgeRadius M (lengthRow n K k) (observationLevel t)

theorem sizeOK {a K M n : ℕ} (ha : K+1 ≤ a) (hM : 0 < M)
    (hn : M ≤ n) (hn4 : 4 ≤ n) (r : ℕ) :
    SizeOK K M n (width r) (budget a n r) (scale a n r) := by
  have ha1 : 1 ≤ a := by omega
  have hn1 : 1 ≤ n := by omega
  have ht := scale_ge ha1 n r
  have hb : lengthRow n K (width r) ≤ budget a n r := lengthRow_le ha n _
  have hkt : 2*width r ≤ scale a n r :=
    (Nat.mul_le_mul_left 2 (budget_ge_width ha1 hn1 r)).trans (twice_le_pow _)
  exact ⟨lengthRow_ge hn1 _ _, hb, row_diameter hkt,
    observation_gap (hn4.trans ht) hM (hn.trans ht) (hb.trans (scale_ge_budget a n r))⟩

end AnalyticOverlaps.Limit
