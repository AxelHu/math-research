import CutOverlaps.PacketGainStageCost

/-! Specializing the marker tests to the independent experiment
requires only two disjointness statements and scalar estimates. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : I → Piece G) (H : Y → Piece G) (J : Γ → Piece G)

local notation "Z" => ((Clock.Dial t j × I) × Y × Γ)
local notation "ν" => Measure.prod (Measure.prod (Clock.dialLaw t j) ξ) (Measure.prod ρ γ)

local notation "N" => packet ρ γ ξ f g d marks L H J t j
local notation "A₀" => (fun z : Z => Clock.dial G f g t j (Prod.fst (Prod.fst z)))
local notation "L₀" => (fun z : Z => L (Prod.snd (Prod.fst z)))
local notation "M₀" => (middle (C := Clock.Dial t j × I) H J)
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)

local notation "Q" => ThreeSegment.draw N r analytic h law hn hm
local notation "LABEL" => ThreeSegment.packetLabel N r analytic h law hn hm c

variable {X : Type} [Fintype X] [Nonempty X]
    {δ W D C : ℝ} {H₀ b F J₀ R₀ l : ℕ} {V : Type}

theorem recovered (idx : Γ → X)
    (test : ThreeTests r analytic d marks n c b J₀ H₀ F
      (δ/4+(1+letterCost G)*b) δ)
    (small : count ((Clock.Dial t j × I) × X) ≤ δ/4*n)
    (apart : ∀ y y', ∀ t t', (H y).act t = (H y').act t' → y = y')
    (gate : DisjointClass J idx)
    (cut : (d.length : ℝ) ≤ D*n)
    (scale : ∀ z : Z, Pressure.loss G.family.system.scale (M₀ z).value.val ≤ W*n)
    (linear : (N).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J₀*n)
    (head : 1+D ≤ b) (mid : W/(-Pressure.bits G.family.system.hi) + D ≤ b)
    (old : (J₀:ℝ)*R₀ + D ≤ b) (total : C+(J₀:ℝ)*R₀ ≤ H₀)
    (P : Word (Q).A l → V) (report : Clock.report Q P (F*l*n)) :
    Clock.FromRight Q LABEL P (δ*l*n) := by
  exact reports ν d marks A₀ L₀ M₀ r analytic h law hn hm (exposed idx)
    test small (disjoint H J idx apart gate) cut scale linear short copies
    head mid old total P report

theorem short_original (linear : (N).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J₀*n)
    (total : C+(J₀:ℝ)*R₀ ≤ H₀) (u : (Q).A) :
    n ≤ (((N).original r analytic h law hn hm).piece u).length ∧
      (((N).original r analytic h law hn hm).piece u).length ≤ H₀*n := by
  have cmp : (m:ℝ) ≤ J₀*(n:ℝ) := by exact_mod_cast copies
  refine ⟨?_,(N).original_length r analytic h law hn hm linear short cmp total u⟩
  change n ≤ ((N).render r u.1.1 u.1.2 u.2).length
  rw [ThreeSegment.render_length]
  omega

end Stage
end DistinctPressure.PacketGain
