import CutOverlaps.PacketGainMapsRead
import CutOverlaps.PacketGainMapsNear

/-! The intermediate estimate for a single record. Candidate
separation is stated entirely on the original interval. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Probe Phase Decision Angles

namespace Source
variable {Γ : Type} [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    {γ : Measure Γ} [IsProbabilityMeasure γ] {ν : Measure unitInterval} [IsProbabilityMeasure ν]
    {ε θ : ℝ} {lo hi N V B : ℕ} {C L b ω : ℝ} {label : Cells Γ}
    (D : Distortion.Data G.map Line.segment)
    (a : Accuracy ε θ) (J : Γ → Piece G)
    (q : Source K) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (d : Piece G) (u : q.A → Scale.Support G.family.system n)
    (extra old H : Cells (Path q.A)) {j : ℕ}
    {bad : Set (Path q.A)}

local notation "W" => (symbol u)
local notation "P" => (symbol (front G analytic (Piece.value d) n c ∘ u))
local notation "Tᵤ" => Scale.Support G.family.system n
local notation "CODE" => (fun x : Path (Source.A q) => u (x 0))
local notation "R₀" => (Defect.resolution n j)
local notation "O" => (Cells.pair (base P extra old) (Source.atScale q (R₀/2)))

theorem middle_geometry
    (big : 2 ≤ C) (large : 2*D.maximum ≤ C)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N)
    (bound : Budget D a C L N V B (Fintype.card Tᵤ))
    (rich : ∀ y : unitInterval, (1-a.η)*N ≤
      entropy γ univ (scalar N (fun i => radial (deriv (J i).wordFun y))) label)
    (fresh : Fresh q.paths ((W).pair H) γ ν)
    (live : 0 ≤ L) (rate : (2:ℝ)^L ≤ C)
    (lists : ShortTails ν Subtype.val N B a.β)
    (read : (O).refines H)
    (marked : MeasurableSet bad) (rare : q.paths.real bad ≤ 1/(Fintype.card Tᵤ:ℝ))
    (pred : Path q.A → Tᵤ → Piece G)
    (start : V+N ≤ lo) (order : lo ≤ hi)
    (short : ∀ x, ω ≤ (pred x (CODE x)).width)
    (small : 4*period (c*n) ≤ ω) (narrow : period (c*n) ≤ ω*period lo)
    (paid : (2*Fintype.card Tᵤ)*C*b ≤ ω*period hi*period N)
    (near : ∀ x, ∀ y ∈ ((P).pair H).atPoint x, ∀ z ∈ ((P).pair H).atPoint x, ∀ t,
      dist ((pred x (CODE y)).act t) ((pred x (CODE z)).act t) ≤ period (c*n))
    (res : ∀ x ∉ bad, ∀ y z : Tᵤ,
      dist ((pred x y).act 0) ((pred x z).act 0) ≤ period hi →
      ∀ t : unitInterval, dist (evaluate y.val (d.act t)) (evaluate z.val (d.act t)) ≤
        Scale.radius ((G.family.system.letters.card:ℝ)^n) (R₀/8))
    (localize : ∀ x ∉ bad, ∀ y z : Tᵤ, ω * mesh Tᵤ hi ≤
      dist ((pred x z).act 0) ((pred x y).act 0) →
      Localized (pred x z).wordFun (pred x y).wordFun L)
    (observed : ∀ x, ∀ y ∈ H.atPoint x, ∀ z ∈ H.atPoint x, z ∈ extra.atPoint y →
      z ∈ (q.atScale (R₀/2)).atPoint y → (fresh.sample z).1 = (fresh.sample y).1 ∧
      dist (Probe.eval (pred x (CODE y)) J (fresh.sample y))
        (Probe.eval (pred x (CODE z)) J (fresh.sample z)) < b) :
    letI := targetMetric G analytic d.value n
    Middle q u P extra old ε j := by
  letI := targetMetric G analytic d.value n
  letI := Scale.support_nonempty G.family.system n
  have known : Indexing W CODE := fun _ _ h => h
  have given : (W).refines P := fun _ _ h => congrArg (front G analytic d.value n c) h
  refine from_maps D a J big large short_gate thin bound rich fresh live rate lists known given
    read marked rare pred start order short small narrow paid
    (fun x _ => near x) ?_ ?_ ?_
  · intro x good y _ z _ same
    have pos : 0 < (G.family.system.letters.card:ℝ)^n :=
      pow_pos (Nat.cast_pos.mpr G.family.system.nonempty.card_pos) _
    have le := (uniform_distance G analytic d.value (CODE y) (CODE z)
      (Scale.radius_pos pos (R₀/8)).le).mpr (res x good _ _ same)
    exact (Scale.close_label le).symm
  · exact fun x good y _ z _ => localize x good (CODE y) (CODE z)
  · exact fun x _ y hy z hz same => observed x y hy.2 z hz.2 same.1.2.1 same.2

end Source
end DistinctPressure.PacketGain
