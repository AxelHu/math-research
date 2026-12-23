import CutOverlaps.HistoryTailRestart
import CutOverlaps.PacketGainSampleSeed

/-! Stationarity as an identity on every measurable event, first for
one original letter of an arbitrary source and then under restarts. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

abbrev Test (G : Generators σ) := (Piece G → ℝ) → ℝ

def stationary (μ : Measure unitInterval) (T : Test G) :=
  ∀ S : Set unitInterval, MeasurableSet S → μ.real S = T (fun U => μ.real (U.act ⁻¹' S))

variable {q : Source K} {μ : Measure unitInterval}

def draw (r : Original G q) : Test G :=
  fun g => ∑ i, q.ν.real {i} * g (r.piece i)

theorem fixed (r : Original G q) : stationary q.seedLaw (draw r) := by
  intro S mS
  have h : q.seedLaw = ∑ i, q.ν {i} • q.seedLaw.map (Line.Iid.action q.sys i) :=
    Line.Iid.invariant q.ν q.sys q.output_measurable
  have ok (i : q.A) : Line.Iid.action q.sys i = (r.piece i).act :=
    funext fun x => Subtype.ext (r.action i x)
  conv_lhs => rw [measureReal_def,h,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,ok,Measure.map_apply (act_continuous _).measurable mS,
    smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp only [draw,measureReal_def,ENNReal.toReal_mul]

namespace Sep

variable (p : Sep D a)

theorem positive_length (i : p.A) : 0 < (p.piece i).length := by
  by_contra! h
  have up := cost_length (p.piece i)
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at up
  exact (not_le.mpr zero_lt_one) ((p.steep i).trans up)

variable (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

def system : Source (univ : Set unitInterval) :=
  wordSource G hol (fun _ _ _ => mem_univ _) p.ν (fun i => (p.piece i).length)
    (fun i => (p.piece i).value) p.positive_length 1 zero_lt_one

def law := (p.system hol).seedLaw

instance probability : IsProbabilityMeasure (p.law hol) :=
  (p.system hol).seed_probability

theorem initial : stationary (p.law hol) p.avg := by
  let r : Original G (p.system hol) := ⟨p.piece,p.positive_length,
    fun i x => original_eq G hol (p.piece i).value x⟩
  intro S mS
  have h := fixed r S mS
  change (p.law hol).real S = ∑ i : p.A,
    p.ν.real {i} * (p.law hol).real ((p.piece i).act ⁻¹' S) at h
  simp only [p.weight] at h
  exact h

theorem restart_fixed (n k : ℕ) : stationary (p.law hol) (p.restart n k).avg := by
  intro S mS
  let g := fun U : Piece G => (p.law hol).real (U.act ⁻¹' S)
  have h (U : Piece G) : p.toDraw.BalancedAt g 0 U := by
    rw [Draw.BalancedAt,zero_mul,add_zero]
    exact (p.initial hol _ ((act_continuous U).measurable mS)).symm
  have id := p.restart_balanced h n k (Piece.empty G)
  simp only [Draw.BalancedAt,Piece.empty_left,zero_mul,add_zero] at id
  exact id.symm

end Sep
end CutOverlaps.History.Tail
