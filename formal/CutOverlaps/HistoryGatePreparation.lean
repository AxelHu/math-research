import CutOverlaps.HistoryGateSmall
import CutOverlaps.HistoryMacroActual

/-! The same separated subsystem and the same selectors are used for
both gates, for the tail estimates and for the old-record tests. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Assembly
open Cells Phase Tail
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {J M B₀ L₀ R E C F n m : ℕ} {a δ ε η θ β : ℝ}
    {D : Distortion.Data G.map Line.segment}
    (p : Sep D a) (L : Bool → Piece G) (T : Fin J → Piece G)

abbrev main (n B₀ : ℕ) := p.restart n B₀
abbrev component (n L₀ : ℕ) := p.restart n (2*L₀)
abbrev sideLaw (n L₀ M J : ℕ) := Gate.law (component p n L₀) M J
abbrev side (n L₀ M : ℕ) := Gate.word (component p n L₀) (Gate.link L T) M
abbrev size (B₀ M L₀ : ℕ) := B₀+6*M*L₀

abbrev front (n B₀ : ℕ) := (main p n B₀).piece

variable [NeZero J]

structure Prepared (p : Sep D a) (L : Bool → Piece G) (T : Fin J → Piece G)
    (B₀ L₀ M n : ℕ) (δ ε η b : ℝ) : Prop where
  small : Gate.Small (sideLaw p n L₀ M J) (side p L T n L₀ M)
    (Gate.idx (component p n L₀) M J) (Gate.seen (component p n L₀) M J)
    (L₀*n) ((6*M*L₀:ℕ)*n:ℝ) (Gate.overhead p L₀ M b) a η
  joint : Batch D n (size B₀ M L₀) a n
    ((main p n B₀).ν.prod (sideLaw p n L₀ M J))
    (fun z => (front p n B₀ z.1).join (side p L T n L₀ M z.2))
  profile : Profile.Good D J δ (size B₀ M L₀*n) n n
    ((main p n B₀).ν.prod (sideLaw p n L₀ M J))
    (fun z => (front p n B₀ z.1).join (side p L T n L₀ M z.2))
  precise : ∀ N ≥ n, Gate.Precise D M N
  gain : ∀ N ≥ n, Gate.Gain L T M N δ ε η
  fee : toll D ≤ n

theorem prepare (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (r : Profile.Ready p hol δ J) (err : 0 ≤ ε) {b : ℕ}
    (link : ∀ s, Tail.charge D (Gate.link L T s) ≤ b)
    (active : 0 < M) (long : 0 < L₀)
    (gain : ∀ᶠ N in atTop, Gate.Gain L T M N δ ε η) (B₀ : ℕ) :
    ∀ᶠ n in atTop, Prepared p L T B₀ L₀ M n δ ε η b := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((Gate.precise D M).and gain)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop J,
    Profile.core p hol L T r link B₀ L₀ M,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (toll D)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (B₀*(p.extra+toll D)+toll D+Gate.overhead p L₀ M b))] with n big wide core fee cost
  have room : n ≤ L₀*n := Nat.le_mul_of_pos_left _ long
  have now := hk _ (big.trans room)
  have body := (p.batch r.rate n B₀).concat (Gate.restarted L T p r.rate link n L₀ M)
  exact ⟨Gate.small p hol L T r err link active (wide.trans room) now.1 now.2,
    body.weaken cost,core,fun N h => (hk N (big.trans h)).1,
    fun N h => (hk N (big.trans h)).2,fee⟩

end CutOverlaps.History.Assembly
