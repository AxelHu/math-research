import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact local charges on a path without separators. -/

noncomputable section
namespace SharpChain.Separation

/-- The asymmetric cut test, in either orientation. -/
def Test (x m z n : ℝ) : Prop :=
  1 < x - m + (z - n) ∧ (3 * (1-x) < z-n ∨ 3 * (1-z) < x-m)

/-- The cost of an edge between two ranks, including half of each
squared maximum point mass. -/
def cost (x m y k : ℝ) : ℝ :=
  ((x+y-1)^2 + x*y + m^2 + k^2) / 2

theorem cost_comm (x m y k : ℝ) : cost x m y k = cost y k x m := by
  unfold cost
  ring

theorem cost_nonneg {x m y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ cost x m y k := by
  unfold cost
  linarith only [sq_nonneg (x+y-1), mul_nonneg hx hy, sq_nonneg m, sq_nonneg k]

theorem cost_same {x m y k : ℝ}
    (h : (2/5 ≤ x ∧ 2/5 ≤ y) ∨ (x < 2/5 ∧ y < 2/5)) :
    1/10 ≤ cost x m y k := by
  have hd : 0 ≤ (x-2/5)*(y-2/5) := by
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha.le) (sub_nonpos.mpr hb.le)
  unfold cost
  linarith only [hd, sq_nonneg (x-2/5), sq_nonneg (y-2/5), sq_nonneg m, sq_nonneg k]

private theorem cost_mid {x m y k : ℝ} (h : 2/5 ≤ x) (hx : x < 2/3) :
    1/9 + m^2 ≤ 2 * cost x m y k := by
  have hd : 0 ≤ (x-2/15)*(2/3-x) :=
    mul_nonneg (by linarith only [h]) (sub_nonneg.mpr hx.le)
  unfold cost
  linarith only [hd, sq_nonneg (y+3*x/2-1), sq_nonneg k]

private theorem cost_high {x m y k : ℝ} (hx : 2/3 ≤ x) (hy : 0 ≤ y) :
    (1-x)^2 + m^2 ≤ 2 * cost x m y k := by
  have hd : 0 ≤ y*(y+3*x-2) := mul_nonneg hy (by linarith only [hy,hx])
  unfold cost
  linarith only [hd, sq_nonneg k]

private theorem small_root {x : ℝ} (h : x^2 < 1/153) : x < 1/12 := by
  by_contra! hn
  nlinarith only [h, hn]

private theorem asymmetric {x m y k z n : ℝ} (hx : 2/5 ≤ x)
    (hl : x < 2/3) (hy : 0 ≤ y) (hz : 2/3 ≤ z)
    (h : cost x m y k + cost y k z n < 1/17) : Test x m z n := by
  rw [cost_comm y k z n] at h
  have h1 := cost_mid (m := m) (y := y) (k := k) hx hl
  have h2 := cost_high (m := n) (k := k) hz hy
  have hm : m < 1/12 := small_root (by linarith only [h,h1,h2,sq_nonneg (1-z),sq_nonneg n])
  have hn : n < 1/12 := small_root (by linarith only [h,h1,h2,sq_nonneg (1-z),sq_nonneg m])
  have hv : 1-z < 1/12 := small_root (by linarith only [h,h1,h2,sq_nonneg n,sq_nonneg m])
  exact ⟨by linarith only [hx, hm, hn, hv], Or.inr (by linarith only [hx, hm, hv])⟩

/-- Two high levels separated by one level pay at least 1/17 unless
the geometric cut test holds. -/
theorem cost_two {x m y k z n : ℝ} (hx : 2/5 ≤ x) (hy : 0 ≤ y)
    (hz : 2/5 ≤ z) (ht : ¬ Test x m z n) :
    1/17 ≤ cost x m y k + cost y k z n := by
  by_contra! h
  rcases lt_or_ge x (2/3) with hxl | hxh
  · rcases lt_or_ge z (2/3) with hzl | hzh
    · rw [cost_comm y k z n] at h
      linarith only [h, cost_mid (m := m) (y := y) (k := k) hx hxl,
        cost_mid (m := n) (y := y) (k := k) hz hzl, sq_nonneg m, sq_nonneg n]
    · exact ht (asymmetric hx hxl hy hzh h)
  rcases lt_or_ge z (2/3) with hzl | hzh
  · rw [add_comm, cost_comm y k z n, cost_comm x m y k] at h
    obtain ⟨hs, hf⟩ := asymmetric hz hzl hy hxh h
    exact ht ⟨by linarith only [hs], hf.symm⟩
  rw [cost_comm y k z n] at h
  have h1 := cost_high (m := m) (k := k) hxh hy
  have h2 := cost_high (m := n) (k := k) hzh hy
  have hs : 1 < x-m+(z-n) := by
    by_contra! hn
    linarith only [h,h1,h2,hn,sq_nonneg (1-x-1/4),sq_nonneg (m-1/4),
      sq_nonneg (1-z-1/4),sq_nonneg (n-1/4)]
  have ha : z-n ≤ 3*(1-x) := le_of_not_gt fun g => ht ⟨hs, Or.inl g⟩
  have hb : x-m ≤ 3*(1-z) := le_of_not_gt fun g => ht ⟨hs, Or.inr g⟩
  linarith only [h,h1,h2,ha,hb,sq_nonneg (1-x-4/17),sq_nonneg (m-1/17),
    sq_nonneg (1-z-4/17),sq_nonneg (n-1/17)]

end SharpChain.Separation
