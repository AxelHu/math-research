import CutOverlaps.HistoryScanProbe
import CutOverlaps.HistoryScanTerminal

/-! The two-dimensional lattice test extends to the plane,
with a fixed change in the Lipschitz constant. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components

open Step.Plane

def anchor (L : ℕ) (z : GridPoint) : ℂ := ⟨z.1 * period L,z.2 * period L⟩

theorem read_anchor (L : ℕ) (z : GridPoint) : pairDigit L (anchor L z) = z := by
  simp [pairDigit,anchor,digit,mul_div_cancel_right₀ _ (period_pos _).ne']

theorem anchor_bound (L : ℕ) (z w : GridPoint) :
    Step.Plane.gap z w * period L ≤ 2*dist (anchor L z) (anchor L w) := by
  have h := Complex.abs_re_le_norm (anchor L z - anchor L w)
  have t := Complex.abs_im_le_norm (anchor L z - anchor L w)
  simp only [Complex.sub_re,Complex.sub_im,anchor,← sub_mul,abs_mul,
    abs_of_pos (period_pos _)] at h t
  rw [Step.Plane.gap,add_mul,dist_eq_norm,two_mul]
  exact add_le_add h t

theorem anchor_close (L : ℕ) (x : ℂ) :
    dist x (anchor L (pairDigit L x)) ≤ 2*period L := by
  rw [dist_eq_norm,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (Clock.rounding L x.re) (Clock.rounding L x.im))

theorem physical {L k : ℕ} (ok : k ≤ L) {f : GridPoint → ℝ} (p : Step.Plane.Probe (2^k) f) :
    ∃ g : ℂ → ℝ, Test (period (L-k)) g ∧ ∀ z, g (anchor L z) = f z := by
  let a := fun x => f (pairDigit L x)
  have eq (z) : a (anchor L z) = f z := congrArg f (read_anchor _ _)
  let r := period (L-k)
  have pr : 0 < r := period_pos _
  have speed : LipschitzOnWith ⟨2/r,by positivity⟩ a (range (anchor L)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [eq,eq,NNReal.coe_mk,Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ pr]
    have h := mul_le_mul_of_nonneg_right (p.2 i j) (period_pos L).le
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_assoc,Clock.shift_period ok] at h
    exact h.trans (anchor_bound _ _ _)
  obtain ⟨g,lip,hg⟩ := speed.extend_real
  refine ⟨clip ∘ g,⟨pr,fun x => clip_range _,?_⟩,?_⟩
  · intro x y
    have h := lip.dist_le_mul x y
    rw [NNReal.coe_mk,Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ pr] at h
    exact (mul_le_mul_of_nonneg_right (clip_speed _ _) pr.le).trans h
  intro z
  rw [Function.comp_apply,← hg (mem_range_self z),eq,clip_fix (p.1 z)]

theorem rounded {L k : ℕ} (ok : k ≤ L) {g : ℂ → ℝ} {f : GridPoint → ℝ}
    (t : Test (period (L-k)) g) (read : ∀ z, g (anchor L z) = f z) (x : ℂ) (b : GridPoint) :
    f (pairDigit L x+b) - f (pairDigit L x+0) ≤
      (g (x+anchor L b) - g x) + 8 * period k := by
  let z := pairDigit L x
  have e : anchor L (z+b) = anchor L z + anchor L b := by
    apply Complex.ext <;> simp [anchor,add_mul]
  have h := t.delta (anchor L b) (anchor L z) x
  rw [dist_comm] at h
  have c := h.trans (mul_le_mul_of_nonneg_left (anchor_close L x) (by norm_num))
  rw [← e,read,read] at c
  have m : period k * period (L-k) = period L := by
    rw [←Clock.split_period,Nat.add_sub_of_le ok]
  change _ - f (z+0) ≤ _
  rw [add_zero]
  refine sub_le_iff_le_add'.mp ?_
  apply le_of_mul_le_mul_right _ t.pos
  rw [mul_assoc 8,m]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) t.pos.le).trans ?_
  linarith only [c]

end CutOverlaps.History.Sets.Scan
