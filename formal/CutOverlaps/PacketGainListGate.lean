import CutOverlaps.PacketGainListTail

/-! The same bounded-scale gate works for all coarse cells and
candidates. Its data do not involve a test band or the fixed
continuation used to localize a particular difference. -/

noncomputable section
open Set MeasureTheory CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase TestGeometry

variable {Γ Y A : Type*} [MeasurableSpace Γ] [MeasurableSpace Y] [Nonempty A]
    {f : A → ℝ → ℝ} {P J : ℝ → ℝ} {ν : Measure Y} {tail : Y → ℝ}
    {C L W M ρ β : ℝ} {N k V B c b : ℕ} {label : Cells Γ}
    (d : Distortion.Data f Line.segment)

structure Gate (f : A → ℝ → ℝ) (label : Cells Γ) (N V : ℕ) (C : ℝ) where
  act : Γ → ℝ → ℝ
  spell : ∀ g, Spells f (act g)
  level : Γ → ℕ
  high : ∀ g, level g ≤ V
  scale : ∀ g, ∀ y ∈ Line.segment, comparable C ‖deriv (act g) y‖ (period (level g))
  near : ∀ g h, h ∈ label.atPoint g →
    ∀ y ∈ Line.segment, dist (act g y) (act h y) ≤ period N

theorem period_sum (a b : ℕ) : period (a+b) = period a * period b := by
  simp only [period,tolerance_nat,pow_add]

namespace Gate
variable (q : Gate f label N V C)

def forecast (tail : Y → ℝ) (P : ℝ → ℝ) (g : Γ) (y : Y) :=
  P (q.act g (tail y))

def read (tail : Y → ℝ) (y : Y) (g : Γ) :=
  radial (deriv (q.act g) (tail y))

def size (k : ℕ) (g : Γ) := period (k-q.level g)

theorem size_le (room : V+N ≤ k) (g : Γ) : q.size k g ≤ period N := by
  have := q.high g
  exact tolerance_anti (Nat.cast_le.mpr (show N ≤ k-q.level g by omega))

theorem size_eq (room : V+N ≤ k) (g : Γ) :
    q.size k g * period (q.level g) = period k := by
  have := q.high g
  rw [size,← period_sum,Nat.sub_add_cancel (by omega)]

structure PairTest (q : Gate f label N V C) (J P : ℝ → ℝ)
    (k : ℕ) (W M L ρ : ℝ) : Prop where
  spell : Spells f P
  room : V+N ≤ k
  positive : 0 < N
  lower : 0 ≤ W
  upper : 0 ≤ M
  bands : ∀ g, ∀ y ∈ Line.segment, Band J P (q.act g) y W M (q.size k g) (period N) ρ
  localize : ∀ g h, h ∈ label.atPoint g → ∀ y ∈ Line.segment,
    |radial (discrepancy J P (q.act g y))-radial (discrepancy J P (q.act h y))| ≤
      L * period N

variable {q}

theorem PairTest.short (p : q.PairTest J P k W M L ρ) : period N ≤ 1/2 := by
  have h : period 1 = 1/2 := by simp only [period,tolerance_nat,pow_one]
  exact (tolerance_anti (Nat.cast_le.mpr p.positive)).trans_eq h

theorem PairTest.witness (p : q.PairTest J P k W M L ρ)
    {y z : ℝ} (hy : y ∈ Line.segment) (hz : z ∈ Line.segment)
    (g : Γ) (hit : dist (J (q.act g y)) (P (q.act g z)) < ρ) :
    dist z y ≤ 2*d.maximum*M*q.size k g :=
  (single d p.spell (q.spell g) hy hz (period_pos _)
    (q.size_le p.room g) p.short p.lower p.upper (p.bands g y hy) hit).2.1

end Gate
end DistinctPressure.PacketGain.Probe
