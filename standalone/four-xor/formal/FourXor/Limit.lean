module

public import FourXor.Main
public import FourLower

@[expose] public section

noncomputable section

namespace FourXor

open FourGame

open FourAnalysis.Inversion FourLower Filter

lemma small_rate {ε : ℝ} (hε : 0 < ε) {C : ℕ} (hC : 0 < C) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ (2 : ℝ) ^ (-(k : ℝ) / (8 * (C : ℝ)^2)) < ε := by
  let a := (-1 : ℝ) / (8 * (C : ℝ)^2)
  have ha : a < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hlt : (2 : ℝ)^a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop N).and (ht.eventually_lt_const hε)).exists
  refine ⟨k, hk, ?_⟩
  rw [show -(k : ℝ) / (8 * (C : ℝ)^2) = a * k by unfold a; ring,
    Real.rpow_mul_natCast (by norm_num)]
  exact h

/-- Arbitrarily small classical bias with exact quantum play, at
arbitrarily large scales. The bias is the supremum over all sign tables. -/
theorem arbitrarily_small {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k : ℕ, N < k ∧
      let G := FourAlgebra.Space (1024*k)
      ∃ (D : Diagonal G) (s : G × G → Angle),
        (∀ i j, i ≠ j → Function.Bijective (fun x => (D.questions i x, D.questions j x))) ∧
        PerfectFor (Bool × WeylBasis G) D.questions (fun x => cis (s x)) ∧
        SpectralBound D s (2^k) ∧
        signBias (D.questions 0) (D.questions 1) (D.questions 2) (D.questions 3)
          (fun x => cis (s x)) < ε := by
  obtain ⟨k,hk,ht⟩ := small_rate hε (genuineCost_pos 1024) N
  obtain ⟨_,_,_,D,s,hb,hq,hd,_,hu⟩ := separation ((Nat.zero_le _).trans_lt hk)
  refine ⟨k, hk, D, s, hb, hq, hd, ?_⟩
  exact lt_of_le_of_lt ((sign_le_complex _ _ _ _ _).trans (complex_le _ _ _ _ _ hu)) ht

end FourXor
