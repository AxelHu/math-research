import CutOverlaps.PacketGainReuseLaw
import CutOverlaps.PacketGainChargesDirect
import CutOverlaps.PacketGainBaseClock

/-! The constants in the length budget are fixed before taking n
large. The old alphabet is fixed, so no separate bound on the
spelling length of its strings is needed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}
open Filter

theorem copies_positive (o : Source K) {b : ℝ} (hb : 0 < b) (hn : 0 < n) :
    0 < o.data.copies b n := by
  have h := o.data.enough_slots b n
  by_contra! low
  rw [Nat.eq_zero_of_le_zero low,zero_mul,Nat.cast_zero] at h
  exact (not_le_of_gt (mul_pos hb (Nat.cast_pos.mpr hn))) h

def ThreeSegment.Linear (s : ThreeSegment G) (n : ℕ) (C : ℝ) : Prop :=
  ∀ e, ((s.outer e).length:ℝ) + n + 2*s.k + (s.bridge e).length ≤ C*n

theorem padded_length (o : Source K) (r : Original G o) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ThreeSegment G, s.Linear n C →
      ∀ (e : s.E) (v : Word o.A (o.data.copies b n)) (x : Scale.Support G.family.system n),
        ((s.render r e v x).length:ℝ) * symbolCost G ≤ ((n^2:ℕ):ℝ) := by
  obtain ⟨L,short⟩ := r.short
  have top := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [top.eventually (eventually_ge_atTop ((C+(b+1)*L)*symbolCost G)),
    eventually_ge_atTop o.data.slots] with n large size
  intro s many e v x
  have bound := o.data.slots_upper hb.le size
  rw [Nat.cast_mul] at bound
  have one : (1:ℝ) ≤ o.data.slots := by exact_mod_cast o.data.slots_pos
  have copies := (le_mul_of_one_le_right (Nat.cast_nonneg (o.data.copies b n)) one).trans bound
  have old : ((r.row v).length:ℝ) ≤ (o.data.copies b n:ℝ) * L := by
    exact_mod_cast r.row_length short v
  have estimate : ((s.render r e v x).length:ℝ) ≤ (C+(b+1)*L)*n := by
    rw [s.render_length]
    push_cast
    linarith only [many e,old,mul_le_mul_of_nonneg_right copies (Nat.cast_nonneg L)]
  have low : 0 ≤ symbolCost G := generator_cost_nn G
  refine (mul_le_mul_of_nonneg_right estimate low).trans ?_
  rw [Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg n)]

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => s.draw r analytic h law hn hm
local notation "U" => s.target r analytic h law hn hm
local notation "E" => s.extras r analytic h law hn hm
local notation "V" => s.copies r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))

theorem inverse (short : ∀ (e : s.E) (v : Word o.A m) (x : Scale.Support G.family.system n),
        ((s.render r e v x).length:ℝ) * symbolCost G ≤ ((n^2:ℕ):ℝ)) :
    (Q).Inverse (n^2) := by
  refine inverse_word (G := G) ?_
  intro a
  let p := s.render r a.1.1 a.1.2 a.2
  exact ⟨p.length,p.value,(s.original r analytic h law hn hm).action a,short _ _ _⟩

end ThreeSegment
end DistinctPressure.PacketGain
