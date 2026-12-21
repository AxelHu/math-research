import ReflectedPins.LinearBarrier

/-! Stop the set of marks at any chosen centre. The row data and all numerical tolerances remain unchanged. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b : ℕ} {q E w : ℝ} (R : Rows n p q E)

def untilMark (b : ℕ) : Rows n p q E where
  S := R.S.filter (· ≤ b)
  x := R.x
  α := R.α
  cap := R.cap
  start := fun u hu => R.start u (mem_filter.mp hu).1
  stop := fun u hu => R.stop u (mem_filter.mp hu).1
  size := R.size
  qpos := R.qpos
  qle := R.qle
  start_zero := R.start_zero
  active_zero := fun u hu => R.active_zero u (mem_filter.mp hu).1
  spatial := R.spatial
  joint := R.joint
  ceiling := R.ceiling
  nonneg := R.nonneg
  rank := R.rank
  input := R.input
  variation := R.variation
  row := fun u hu => R.row u (mem_filter.mp hu).1

theorem all_marks (A : Tuning p w) (hw : 0 < w) (he : E ≤ A.δ*n) (hi : R.Integral)
    (hp : 0 ≤ rate p q) (hq : 0 < q) (hb : b ∈ R.S) :
    3*q/16*R.M b ≤ R.z b+Joint.linearFactor q*(w*n) := by
  obtain ⟨hn,hE,hW,hB⟩ := A.control R.size he
  have h : b ∈ (R.untilMark b).S := mem_filter.mpr ⟨hb,le_rfl⟩
  have hh := (R.untilMark b).final_mark hp hi hq A.A A.width A.cutoff
    (mul_pos A.time hn) hw.le hW hB h (fun v hv => (mem_filter.mp hv).2)
  have hm : R.M b ≤ ((R.untilMark b).S.card:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*q/16)).trans
  apply hh.trans
  change R.z b+2*E+markError q w E n ≤ R.z b+_
  have hu := Joint.decay hq.le R.size hE
  unfold Joint.remainder at hu
  linarith only [hu,R.pos,mul_nonneg hq.le R.pos.le,mark_error_pos hq.le hw.le R.pos.le n]

end Rows

end ReflectedPins
