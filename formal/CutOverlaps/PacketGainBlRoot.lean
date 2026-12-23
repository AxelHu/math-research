import CutOverlaps.PacketGainBlFree

/-! Charge one logarithmic factor at a time. If a zero has
multiplicity, its center appears only once among the bad points. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

open scoped Classical
variable {x : ℂ} {ε : ℝ} {k : ℕ} {Z : Finset ℂ}

theorem Local.add_zero (hr : 0 < r) (pos : 0 < ε)
    (hz : f z = 0) (good : Local (remove r z f) c r A ε k Z) :
    Local f c r A ε (k+1) (insert z Z) := by
  have forget (x) (hx : Safe (insert z Z) c r ε x) : Safe Z c r ε x :=
    ⟨hx.1,fun t ht => hx.2 _ (Finset.mem_insert_of_mem ht)⟩
  have away (x) (hx : Safe (insert z Z) c r ε x) : ε ≤ dist x z :=
    hx.2 _ (Finset.mem_insert_self _ _)
  have info (x) (hx : Safe (insert z Z) c r ε x) :=
    log_equation hr hz (pos.trans_le (away x hx)) (good.live _ (forget x hx))
  refine ⟨(Finset.card_insert_le _ _).trans (Nat.add_le_add_right good.size 1),
    fun x hx => (info x hx).1,?_,?_⟩
  · intro x hx
    have cost := good.cost _ (forget x hx)
    unfold deficit at cost ⊢
    rw [Nat.cast_succ,add_mul,one_mul]
    have le := Real.log_le_log pos (away x hx)
    have loss : Real.log (10*r) - Real.log ε ≤ price r ε :=
      le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    linarith only [cost,(info x hx).2,le,loss]
  intro x y hx hy
  rw [Nat.cast_succ,add_mul,one_mul,add_mul]
  have le : 1/ε ≤ speed r ε := le_add_of_nonneg_left
    (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) hr.le)
  have extra : dist x y / ε ≤ speed r ε * dist x y := by
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right le dist_nonneg
  have cmp := (log_distance pos (away x hx) (away y hy)).trans extra
  linarith only [good.oscillation x y (forget x hx) (forget y hy),cmp,
    (info x hx).2,(info y hy).2]

theorem Bounded.localize (hf : Bounded f c r A)
    (hr : 0 < r) (ha : 0 < A) (pos : 0 < ε) (small : ε ≤ r)
    (hw : dist w c ≤ r) (anchor : A < 2^k * ‖f w‖) :
    ∃ Z : Finset ℂ, Local f c r A ε k Z := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero,one_mul] at anchor
    exact (not_lt_of_ge (hf.bound w (mem_closedBall.mpr (by linarith only [hr,hw]))) anchor).elim
  | succ k ih =>
    by_cases free : ∀ z, dist z c ≤ 4*r → f z ≠ 0
    · exact ⟨∅,hf.zero_free hr ha pos small hw anchor free⟩
    push Not at free
    obtain ⟨z,near,hz⟩ := free
    have step := gain hr near hz hw
    rw [pow_succ,mul_assoc] at anchor
    obtain ⟨Z,good⟩ := ih (hf.remove_zero hr near hz)
      (anchor.trans_le (mul_le_mul_of_nonneg_left step (by positivity)))
    exact ⟨_,Local.add_zero hr pos hz good⟩

end DistinctPressure.PacketGain.Localization
