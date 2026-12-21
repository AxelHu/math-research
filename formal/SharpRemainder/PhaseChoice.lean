import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switches in the conditional lower endpoint

On the middle interval let x = 1/2 + (p - 1/2) s. The three
coordinates are 1, t = 1 - s and l = (p - 1/2) t / p. A common
constant has been removed from their values. Ties at the two roots
are included in the comparisons.
-/

noncomputable section

namespace SharpRemainder.PhaseChoice

def line (a b s : ℝ) := (1 - s) * a + s * b

def crossing (a b : ℝ) := -a / (b - a)

theorem interior {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    0 < crossing a b ∧ crossing a b < 1 := by
  have h : 0 < b - a := by linarith
  unfold crossing
  exact ⟨div_pos (neg_pos.mpr ha) h, (div_lt_iff₀ h).mpr (by linarith)⟩

theorem order {a b c e : ℝ} (ha : a < 0) (hb : b < 0)
    (hc : 0 < c) (he : 0 < e) (hd : 0 < e * a - c * b) :
    crossing a c < crossing b e := by
  have h₁ : 0 < c - a := by linarith
  have h₂ : 0 < e - b := by linarith
  unfold crossing
  rw [div_lt_div_iff₀ h₁ h₂]
  linarith only [hd]

private theorem compare {a b s v u k : ℝ} (ha : a < 0) (hb : 0 < b)
    (hk : 0 < k) (heq : v - u = k * line a b s) :
    (v ≤ u ↔ s ≤ crossing a b) ∧ (u ≤ v ↔ crossing a b ≤ s) := by
  have h : 0 < b - a := by linarith
  have h₁ : v ≤ u ↔ line a b s ≤ 0 := by
    rw [← sub_nonpos, heq]
    simpa using (mul_le_mul_iff_right₀ hk : k * line a b s ≤ k * 0 ↔ line a b s ≤ 0)
  have h₂ : u ≤ v ↔ 0 ≤ line a b s := by
    rw [← sub_nonneg, heq]
    simpa using (mul_le_mul_iff_right₀ hk : k * 0 ≤ k * line a b s ↔ 0 ≤ line a b s)
  rw [h₁, h₂]
  unfold line crossing
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> constructor <;> intro hyp <;> linarith only [hyp]

structure Data where
  p : ℝ
  w : ℝ
  d : ℝ
  h₀ : ℝ
  k : ℝ

namespace Data

variable (D : Data)

def x (s : ℝ) := (1 - s) / 2 + s * D.p

def left (s : ℝ) := (D.p - 1/2) * (1 - s) / D.p

def value (s y : ℝ) :=
  (D.h₀ + D.k * (D.x s - D.p)) * y - D.d * y ^ 2

def low (s : ℝ) := D.value s (D.left s)

def knot (s : ℝ) := D.value s (1 - s)

def high (s : ℝ) := D.value s 1 + D.w * (D.x s - 1/2) * (1 - D.x s)

def A := D.h₀ + D.k * (1/2 - D.p) - 2*D.d + D.w * (D.p - 1/2) / 2
def B := D.h₀ + D.k * (1/2 - D.p) - D.d * (2 - 1/(2*D.p))
def C := D.h₀ - D.d + D.w * (D.p - 1/2) * (1 - D.p)

theorem high_gap (s : ℝ) :
    D.high s - D.knot s = s * line D.A D.C s := by
  unfold high knot value x line A C
  ring

theorem low_gap (hp : 1/2 < D.p) (s : ℝ) :
    D.knot s - D.low s = (1 - s) / (2 * D.p) * line D.B D.h₀ s := by
  have h : 0 < D.p := by linarith
  unfold knot low value left x line B
  field_simp
  ring

/-- The three minimizing sets in increasing order of the first-coordinate
parameter s. Endpoint equalities select two candidates, and no third. -/
theorem switches (hp : 1/2 < D.p) (ha : D.A < 0) (hb : D.B < 0)
    (hc : 0 < D.C) (he : 0 < D.h₀)
    (hdet : 0 < D.h₀ * D.A - D.C * D.B) {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    0 < crossing D.A D.C ∧ crossing D.A D.C < crossing D.B D.h₀ ∧
    crossing D.B D.h₀ < 1 ∧
    ((D.high s ≤ D.knot s ∧ D.high s ≤ D.low s) ↔ s ≤ crossing D.A D.C) ∧
    ((D.knot s ≤ D.high s ∧ D.knot s ≤ D.low s) ↔
      crossing D.A D.C ≤ s ∧ s ≤ crossing D.B D.h₀) ∧
    ((D.low s ≤ D.knot s ∧ D.low s ≤ D.high s) ↔ crossing D.B D.h₀ ≤ s) := by
  have h : 0 < D.p := by linarith
  have hdiv : 0 < (1 - s) / (2 * D.p) := div_pos (sub_pos.mpr ht) (by positivity)
  have horder := order ha hb hc he hdet
  obtain ⟨hR, hK⟩ := compare ha hc hs (D.high_gap s)
  obtain ⟨hT, hL⟩ := compare hb he hdiv (D.low_gap hp s)
  refine ⟨(interior ha hc).1, horder, (interior hb he).2, ?_, and_congr hK hT, ?_⟩
  · refine ⟨fun hr => hR.mp hr.1, fun hr => ?_⟩
    exact ⟨hR.mpr hr, (hR.mpr hr).trans (hT.mpr (hr.trans horder.le))⟩
  · refine ⟨fun hl => hL.mp hl.1, fun hl => ?_⟩
    exact ⟨hL.mpr hl, (hL.mpr hl).trans (hK.mpr (horder.le.trans hl))⟩

end Data

/-- The last piece has a further interior tie exactly when the right
endpoint of its affine test is negative. -/
theorem extra_switch {c ψ : ℝ} (hc : 0 < c) :
    (∃ s : ℝ, 0 < s ∧ s < 1 ∧ line c ψ s = 0) ↔ ψ < 0 := by
  constructor
  · rintro ⟨s, hs, ht, hz⟩
    by_contra! h
    have h₁ := mul_pos (sub_pos.mpr ht) hc
    have h₂ := mul_nonneg hs.le h
    exact (add_pos_of_pos_of_nonneg h₁ h₂).ne' hz
  · intro h
    obtain ⟨hl, hu⟩ := interior (neg_lt_zero.mpr hc) (neg_pos.mpr h)
    refine ⟨crossing (-c) (-ψ), hl, hu, ?_⟩
    have hd : 0 < -ψ - -c := by linarith
    unfold line crossing
    field_simp
    ring

end SharpRemainder.PhaseChoice
