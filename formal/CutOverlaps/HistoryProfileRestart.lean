import CutOverlaps.HistoryProfileReady
import CutOverlaps.HistoryProfileMap

/-! The independent stopped restarts form one interval of good
levels. Only the final J starting levels may have a deficit. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ]

variable {i : ℕ} {U : X → Piece G}

theorem edge (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] (pos : 0 ≤ δ)
    (ok : ∀ v, v+J ≤ n → gap ρ J δ (u+v) = 0) :
    band ρ J δ u n ≤ J*(δ*J) := by
  have e : band ρ J δ u (n-J) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hv
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ok v (by omega)
  refine (band_mono ρ (show n ≤ n-J+J by omega)).trans ?_
  rw [band_add,e,zero_add]
  exact band_bound ρ pos J _ _

theorem Good.at_point (h : Good D J δ n c i μ U) (y : unitInterval) (enough : N ≤ n) :
    deficit (μ.map (fun x => (U x).act y)) N J δ ≤ i*(δ*J) := by
  have a := h.bound μ (fun _ => y) (Piece.empty G)
  have mp : MeasurePreserving (@Prod.fst X X) (μ.prod μ) μ :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have eq : observed (μ.prod μ) (watch (Piece.empty G) U (fun _ : X => y)) =
      observed μ (fun x => (U x).act y) := mapped mp (fun x => (U x).act y)
  rw [empty_cost,Nat.ceil_zero,eq] at a
  rw [←band_zero]
  exact (band_mono _ enough).trans a

variable (p : Sep D a) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

def extra (p : Sep D a) (k : ℕ) := ⌈k*(p.extra+toll D)+toll D⌉₊

theorem restarted (r : Ready p hol δ J) (n k : ℕ) :
    Good D J δ (k*n) (extra p k) J (p.restart n k).ν (p.restart n k).piece where
  low x := by rw [Nat.cast_mul]; exact (p.restart_cost n k x).1
  high x := by
    rw [Nat.cast_mul]
    exact ((p.batch r.rate n k).high x).trans (add_le_add le_rfl (Nat.le_ceil _))
  bound := by
    intro Z _ _ _ τ _ z P
    exact edge _ r.nonneg fun _ h => interior p hol r τ z P h

theorem small (r : Ready p hol δ J) (hn : N+J ≤ k*n) (y : unitInterval) :
    deficit ((p.restart n k).ν.map (fun x => ((p.restart n k).piece x).act y)) N J δ = 0 := by
  let u := p.restart n k
  have mp : MeasurePreserving (@Prod.fst u.A u.A) (u.ν.prod u.ν) u.ν :=
    ⟨measurable_fst,Measure.fst_prod⟩
  have eq : observed (u.ν.prod u.ν) (watch (Piece.empty G) u.piece (fun _ : u.A => y)) =
      observed u.ν (fun x => (u.piece x).act y) := mapped mp (fun x => (u.piece x).act y)
  refine Finset.sum_eq_zero fun v hv => ?_
  have lt := Finset.mem_range.mp hv
  have e := interior p hol r u.ν (fun _ => y) (Piece.empty G)
    (show v+J ≤ k*n by omega)
  rw [eq,empty_cost,Nat.ceil_zero,zero_add] at e
  exact e

end CutOverlaps.History.Profile
