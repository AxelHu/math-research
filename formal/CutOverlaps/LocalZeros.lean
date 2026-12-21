import CutOverlaps.ProtectedDisc

/-! An elementary zero count and minimum modulus outside the
excluded disks, both at a prescribed rank. -/

noncomputable section
open Set Metric
open scoped Classical
namespace CutOverlaps.Zeros

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ} {n : ℕ}

theorem local_zeros (pos : 0 < r) (small : 8*r ≤ 1)
    (diff : DifferentiableOn ℂ f (closedBall c (32*r))) (nz : f c ≠ 0)
    (growth : ∀ y ∈ closedBall c (32*r), ‖f y‖ ≤ (2:ℝ)^n * ‖f c‖) :
    ∃ S : Finset ℂ, S.card ≤ n ∧ Protected f c r n S := by
  induction n generalizing f with
  | zero =>
    have live : ∀ y ∈ ball c (8*r), f y ≠ 0 := by
      intro y hy hyz
      obtain ⟨g,eq,_,bound⟩ := peel pos (by positivity) diff growth hy hyz
      have g0 : g c ≠ 0 := by
        intro zero
        exact nz (by simp only [eq,zero,mul_zero])
      have low := norm_pos_iff.mpr g0
      have high := bound c (mem_closedBall_self (by positivity))
      rw [pow_zero,one_mul] at high
      linarith only [high,low]
    exact ⟨∅,le_rfl,free_protected pos small diff growth live⟩
  | succ n prev =>
    by_cases live : ∀ y ∈ ball c (8*r), f y ≠ 0
    · exact ⟨∅,Nat.zero_le _,free_protected pos small diff growth live⟩
    push Not at live
    obtain ⟨w,hw,zero⟩ := live
    obtain ⟨g,eq,dg,bound⟩ := peel pos (by positivity) diff growth hw zero
    have g0 : g c ≠ 0 := by
      intro vanishes
      exact nz (by simp only [eq,vanishes,mul_zero])
    have lower (y) (hy : y ∈ closedBall c (32*r)) :
        ‖g y‖ ≤ (2:ℝ)^n * ‖g c‖ := by
      have q := bound y hy
      rw [pow_succ] at q
      linarith only [q,norm_nonneg (g y)]
    obtain ⟨S,size,h⟩ := prev dg g0 lower
    exact ⟨insert w S,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ size),
      h.restore pos small hw eq dg⟩

end CutOverlaps.Zeros
