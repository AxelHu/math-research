import CutOverlaps.HistoryTailUniform
import CutOverlaps.PacketGainFreshSuffix

/-! Explicit original spellings on both sides of the separated block. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c e : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

open Cylinder
open PacketGain.Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (link : I → Piece G) (front : Y → Piece G) (J : Γ → Piece G)
    {o : Source K} (r : Original G o) {R B R₀ E : ℕ}

def before (i : Tickets s) (u : Clock.Dial t j × I) (x : Scale.Support G.family.system n) :=
  (Clock.dial G f g t j u.1).join
    (d.join ((marks i.1).join ((Piece.mk n x).join
      (d.join ((link u.2).join (d.join (marks i.2.1)))))))

omit [NeZero s] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [Nonempty I] in
theorem before_length (early : t ≤ n) (late : j ≤ n)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (bridge : ∀ z, (link z).length ≤ n)
    (i : Tickets s) (u : Clock.Dial t j × I) (x : Scale.Support G.family.system n) :
    (before f g d marks link i u x).length ≤ 9*n := by
  change (Clock.dial G f g t j u.1).length + (d.length + ((marks i.1).length +
    (n + (d.length + ((link u.2).length + (d.length + (marks i.2.1).length)))))) ≤ _
  rw [Clock.dial_length]
  have := u.1.2.isLt
  have := fixed i.1
  have := fixed i.2.1
  have := bridge u.2
  omega

theorem Exterior.charge (outer : Exterior G R E) (small : toll D ≤ n)
    (U : Piece G) (short : U.length ≤ R*n) : Tail.charge D U ≤ E*n := by
  have length := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr short)
    (generator_cost_nn G)
  rw [Nat.cast_mul] at length
  unfold Tail.charge
  linarith only [cost_length U,length,small,
    mul_le_mul_of_nonneg_right outer.cost (Nat.cast_nonneg n)]

theorem Uniform.tails (h : Uniform G q n L C R θ β)
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ R₀) (copies : m ≤ B*n)
    (budget : 4+B*R₀ ≤ R) (len : L*n ≤ N) :
    Lists (tailLaw d marks r q m) N θ β := by
  letI := ThreeSegment.row_prob o m
  exact h.shifted ((coin s).prod (Clock.row o m)) (tailPiece d marks r)
    (fun v => tail_length d marks r v cut fixed short copies budget) N len

end CutOverlaps.History.Tail
