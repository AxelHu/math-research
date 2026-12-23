import CutOverlaps.HistoryGatePreparation

/-! The three statistical inputs for each prescribed packet. -/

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

variable [NeZero J] {s t j B A : ℕ} [NeZero s] {b : ℝ}
    (f g : σ) (d : Piece G) (marks : Fin s → Piece G)
    {o : Source K} (r : Original G o) {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "ρ" => Tail.Draw.ν (main p n B₀)
local notation "γ" => sideLaw p n L₀ M J
local notation "H₁" => front p n B₀
local notation "U" => side p L T n L₀ M
local notation "S" => Stage.packet ρ γ (Macro.selector J) f g d marks (Gate.link L T) H₁ U t j
local notation "Q" => ThreeSegment.draw S r analytic invar law hn hm
local notation "O" => ThreeSegment.original S r analytic invar law hn hm
local notation "K₀" => size B₀ M L₀

variable {H : ℕ}

set_option maxHeartbeats 900000 in
theorem inputs (stage : Prepared p L T B₀ L₀ M n δ ε η b)
    (active : 0 < M) (pos : 0 ≤ δ) (err : 0 ≤ ε)
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (Gate.link L T i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ A) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*A ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (small : C ≤ K₀) (rate : 12*C*δ ≤ ε*K₀)
    (long : 1 ≤ F) (wide : 4*δ ≤ ε*F)
    (lists : ∀ {q : Source K} (o : Original G q),
      Realization D o n K₀ C a → Uniform G q n H C R θ β) :
    Realization D O n K₀ C a ∧ Uniform G Q n H C R θ β ∧
      Macro.Supply O (K₀*n) F (10*M) (20*M) η := by
  have body := realize_packet ρ γ (Macro.selector J) f g d marks (Gate.link L T)
    H₁ U r analytic invar law hn hm stage.joint early late cut fixed bridge short copies
    first last outer bound stage.fee le_rfl
  exact ⟨body,lists O body,Macro.actual ρ γ f g d marks L T H₁ U r analytic invar law hn hm
    active pos err stage.profile early late cut fixed bridge short copies first last outer
    bound stage.fee small rate long wide stage.precise stage.gain⟩

end CutOverlaps.History.Assembly
