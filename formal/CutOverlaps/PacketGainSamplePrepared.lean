import CutOverlaps.PacketGainSampleTriple

/-! A uniform alphabet and length bound for clock arguments, using
only the original map and the conditional disjointness of the
separated draw. -/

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
local notation "R" => ThreeSegment.original N r analytic h law hn hm
variable {C : ℝ} {J₀ B₀ : ℕ}

theorem draw_count
    (fixed : count (Tickets s) ≤ n) (small : count Z ≤ C*n)
    (copies : m ≤ J₀*n)
    (budget : 1+C+count o.A*J₀+letterCost G ≤ B₀) :
    count (Q).A ≤ B₀*n := by
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  change count (((Tickets s × Z) × Word o.A m) × Scale.Support G.family.system n) ≤ _
  rw [count_prod,count_prod,count_prod,count_word]
  have cmp : (m:ℝ) ≤ J₀*(n:ℝ) := by exact_mod_cast copies
  linarith only [fixed,small,mul_le_mul_of_nonneg_left cmp (count_positive o.A),
    count_target G n,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n)]

theorem triple_prepared {δ W D : ℝ} {b R₀ : ℕ}
    {X : Type} [Fintype X] [Nonempty X] (idx : Γ → X)
    (fixed : count (Tickets s) ≤ n)
    (small : count ((Clock.Dial t j × I) × X) ≤ δ/4*n)
    (apart : ∀ y y', ∀ t t', (H y).act t = (H y').act t' → y = y')
    (gate : DisjointClass J idx)
    (cut : (d.length : ℝ) ≤ D*n)
    (scale : ∀ z : Z, Pressure.loss G.family.system.scale (M₀ z).value.val ≤ W*n)
    (linear : (N).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J₀*n)
    (mid : W/(-Pressure.bits G.family.system.hi) + D ≤ b)
    (total : C+(J₀:ℝ)*R₀ ≤ B₀)
    (budget : 1+(δ/4+(1+letterCost G)*b)+count o.A*J₀+letterCost G ≤ B₀) :
    Clock.Prepared G Q f g B₀ n t j := by
  have size := middle_short d M₀ scale cut mid
  have many := class_count d (disjoint H J idx apart gate) size small
  refine ⟨R,⟨triple_draw ρ γ ξ f g d marks L H J r analytic h law hn hm t j⟩,
    short_original ρ γ ξ f g d marks L H J r analytic h law hn hm linear short copies total,?_⟩
  exact (CutOverlaps.History.Route.choices (Q).ν id).trans
    (draw_count ρ γ ξ f g d marks L H J r analytic h law hn hm fixed many copies budget)

end Stage
end DistinctPressure.PacketGain
