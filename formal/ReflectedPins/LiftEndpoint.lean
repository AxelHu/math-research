import ReflectedPins.Reprice

/-! Endpoint estimates with a paid improvement and padding of the raw row budget. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n b v d k : ℕ} {p q E C D r s t : ℝ} (R : Rows n p q E)

def enlarge {E' : ℝ} (h : E ≤ E') : Rows n p q E' where
  S := R.S
  x := R.x
  α := R.α
  cap := R.cap
  start := R.start
  stop := R.stop
  size := R.size.trans h
  qpos := R.qpos
  qle := R.qle
  start_zero := R.start_zero
  active_zero := R.active_zero
  spatial := R.spatial
  joint := R.joint
  ceiling := R.ceiling
  nonneg := R.nonneg
  rank := R.rank
  input := fun _ hj => (R.input _ hj).trans (add_le_add le_rfl h)
  variation := R.variation.trans h
  row := fun _ hu => (R.row _ hu).trans h

namespace Joint

variable {R : Rows n p q E} (T : R.Joint s t)

def enlarge {E' : ℝ} (h : E ≤ E') : (R.enlarge h).Joint s t where
  value := T.value
  source := T.source.trans (add_le_add le_rfl h)
  pins := T.pins.trans (add_le_add le_rfl h)
  budget := T.budget.trans h
  suffix := fun _ ha => (T.suffix _ ha).trans (add_le_add le_rfl h)

include T

theorem charged (ht : p/2 ≤ t) (g : Gain p q C r)
    (h : ∀ b ∈ R.S, C*R.M b ≤ R.z b+chargeCost n p q E C r) :
    critical (p+1) s t C*n ≤ thresholdCost n p q E C r := by
  by_cases hs : R.S.Nonempty
  · let b := R.S.max' hs
    have hb : b ∈ R.S := max'_mem _ hs
    have he : 0 ≤ (n:ℝ)-2*b := sub_nonneg.mpr (by exact_mod_cast R.stop b hb)
    have hmax (i : ℕ) (hi : i ∈ R.S) : i ≤ b := le_max' R.S i hi
    have hx := R.right_count hb
    rw [filter_eq_self.mpr hmax] at hx
    have hv := T.tail (R.stop b hb) (fun i hi => by have := hmax i hi;omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hv
    have hw := h b hb
    unfold z at hw
    have hm := T.amount
    rw [hx] at hm
    have hu := mul_nonneg g.pos.le he
    unfold rate at hu
    unfold critical thresholdCost
    linarith only [hw,T.source,hv,mul_le_mul_of_nonneg_left hm g.charge,hu]
  · have hh := T.amount
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero] at hh
    have hn := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)
    unfold critical thresholdCost
    linarith only [hh,hn,mul_le_mul_of_nonneg_left hh g.charge,
      g.charge,R.block_nn g,R.base_cost g]

theorem strengthened (ht : p/2 ≤ t) (g : Gain p q D r)
    (hc : D ≤ C) (slope : R.Slope C D) (gap : R.Gap C r) :
    critical (p+1) s t C*n ≤ thresholdCost n p q E C (reprice p q C D r) :=
  T.charged ht (R.new_gain g hc) (fun _ h => R.lift_charge g hc slope gap h)

end Joint

end Rows

end ReflectedPins
