import WeightedSpectrum.FourSelector

/-! Exact finite certificates for the strict sublevel sets of the
capped map score. This includes the two extreme tilts. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open Finset
open Affine (shannon duration score)

variable (S : System) (p : Law)

theorem products_nonempty (n : ℕ) : (S.products n).Nonempty :=
  ⟨_,mem_image_of_mem S.output (level_iff.mpr (List.length_replicate (a:=Letter.low) (n:=n)))⟩

def testSum (n : ℕ) (s x : ℝ) := Dual.partition (S.products n) (S.reference p n) s x

theorem testSum_pos (n : ℕ) (s x : ℝ) : 0 < S.testSum p n s x :=
  Dual.partition_pos (S.products_nonempty n) _ _ _

theorem strong_test_lower {n : ℕ} (hn : 0 < n) {s x : ℝ}
    (h : s ≤ S.strong p n) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ S.testSum p n s x := by
  obtain ⟨u,hu,he⟩ := (S.strong_maximum p hn).1
  change score (S.products n) u (S.reference p n) = S.strong p n at he
  have hd := S.simplex_duration hn hu
  have hh := Dual.score_le_balance (S.reference p n) s hx hd
  have hsum := Dual.balance_le (S.reference p n) s hx.1
    (show ∀ g ∈ S.products n, 0 ≤ u g from fun g _ => hu.1.1 g) hu.2
  have hn0 := mul_nonneg hd.le (sub_nonneg.mpr (h.trans_eq he.symm))
  have hp : 0 < x+1/16 := by linarith [hx.1]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hn0.trans (hh.trans hsum)) hp)

theorem strict_test {n : ℕ} (hn : 0 < n) {s : ℝ} :
    S.strong p n < s ↔ ∃ x ∈ Set.Icc (0:ℝ) 1, S.testSum p n s x < 1 := by
  constructor
  · intro h
    have ht := S.products_nonempty n
    obtain ⟨x,hx,hs⟩ := Dual.supporting ht (S.reference p n) s
    let u := Dual.tilted (S.products n) (S.reference p n) s x
    have hpos : ∀ g, 0 < u g := Dual.tilted_pos ht _ _ x
    have hd : 0 < duration (S.products n) u := by
      refine sum_pos (fun g hg => ?_) ht
      obtain ⟨hl,hr⟩ := S.product_contraction hn hg
      exact mul_pos (hpos g) (neg_pos.mpr (Real.log_neg hl hr))
    have hle : score (S.products n) u (S.reference p n) ≤ S.strong p n :=
      (S.strong_maximum p hn).2 (S.to_values p (fun g => (hpos g).le)
        (Dual.tilted_sum ht _ _ x))
    have hneg := mul_neg_of_pos_of_neg hd (sub_neg.mpr (hle.trans_lt h))
    rw [Dual.score_eq_balance _ _ hd hs, Dual.identity ht _ _ hx.1] at hneg
    refine ⟨x,hx,lt_of_not_ge fun hge => ?_⟩
    have hp : 0 < x+1/16 := by linarith [hx.1]
    exact hneg.not_ge (mul_nonneg hp.le (Real.log_nonneg hge))
  · rintro ⟨x,hx,hs⟩
    exact lt_of_not_ge fun h => hs.not_ge (S.strong_test_lower p hn h hx)

end WeightedSpectrum.Four.System
