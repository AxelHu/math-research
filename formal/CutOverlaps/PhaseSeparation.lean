import CutOverlaps.PhaseWindows

/-! At most one candidate phase produces an enlarged boundary
event in any fixed real coordinate. -/

noncomputable section
namespace CutOverlaps.Phase

variable {k : ℕ} {i j : Fin k} {a t : ℝ}

theorem separate (lt : i < j) (u : near k t (candidate a i) (3*radius k))
    (v : near k t (candidate a j) (3*radius k)) : False := by
  have kp : 0 < k := Nat.zero_lt_of_lt i.isLt
  have p := period_pos k
  have r := radius_pos kp
  obtain ⟨l,hl⟩ := u
  obtain ⟨m,hm⟩ := v
  unfold candidate at hl hm
  obtain ⟨la,lb⟩ := abs_le.mp hl
  obtain ⟨ma,mb⟩ := abs_le.mp hm
  rcases le_or_gt m l with h|h
  · have e : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val < j.val from lt)
    have f : (m:ℝ) ≤ l := by exact_mod_cast h
    linarith only [la,mb,r,mul_le_mul_of_nonneg_right e r.le,mul_le_mul_of_nonneg_right f p.le]
  have e : (j.val:ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
  have f : (l:ℝ) + 1 ≤ m := by exact_mod_cast (show l + 1 ≤ m by omega)
  have g := mul_le_mul_of_nonneg_right f p.le
  have d : 0 ≤ (i.val:ℝ)*radius k := mul_nonneg (Nat.cast_nonneg _) r.le
  linarith only [lb,ma,r,mul_le_mul_of_nonneg_right e r.le,g,d,period_eq kp]

theorem exclusive (u : near k t (candidate a i) (3*radius k))
    (v : near k t (candidate a j) (3*radius k)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (separate h u v).elim
  · exact h
  exact (separate h v u).elim

end CutOverlaps.Phase
