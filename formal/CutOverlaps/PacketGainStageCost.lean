import CutOverlaps.PacketGainStagePacket

/-! Finite budget for the independent construction. These are
the costs in the slot trial, with the width split additively. -/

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

variable {θ b₁ b₂ C₁ C₂ C R η : ℝ}

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ] [Nonempty Y] [Nonempty Γ] in
theorem scale_sum (D : Distortion.Data G.map Line.segment)
    (wide : ∀ y, (H y).cost ≤ b₁+C₁) (deep : ∀ g, (J g).cost ≤ b₂+C₂)
    (budget : C₁+C₂+Pressure.bits D.maximum ≤ C)
    {W : Type} (z : W × Y × Γ) :
    Pressure.loss G.family.system.scale (middle H J z).value.val ≤ b₁+b₂+C := by
  refine ((H z.2.1).cost_upper D (J z.2.2)).trans ?_
  linarith only [wide z.2.1,deep z.2.2,budget]

theorem accounting (nn : 0 ≤ C)
    (short : (d.length:ℝ) ≤ θ*n+C) (fixed : ∀ i, ((marks i).length:ℝ) ≤ C)
    (marker : (t:ℝ) ≤ Real.sqrt n) (clock : (j:ℝ) ≤ θ*n+C)
    (link : ∀ i, ((L i).length:ℝ) ≤ C)
    (scale : ∀ z : Z, Pressure.loss G.family.system.scale (M₀ z).value.val ≤ b₁+b₂+C)
    (width : b₁+b₂+6*C ≤ R*n) (large : Real.sqrt n + 24*C ≤ n)
    {X : Type} (idx : Γ → X) (D : ℝ)
    (positive : 0 < b₁+b₂)
    (slack : η*(b₁+b₂)+(C₁+C₂) ≤ θ*n)
    (wide : (D-η)*b₁-C₁ ≤ Dictionary.price ρ id)
    (deep : (D-η)*b₂-C₂ ≤ entropy γ univ (Dictionary.label id) (Dictionary.label idx)) :
    (N).suffix = d ∧
      (N).Linear n (7*θ+2+R/(-Pressure.bits G.family.system.hi)) ∧
      ∃ w e : ℝ, (N).Priced n θ w (6*C) ∧ e*w ≤ θ*n ∧
        (D-e)*w ≤ Dictionary.price (N).ν id := by
  obtain ⟨e,saved,low⟩ := earns ρ γ ξ f g d marks L H J (t := t) (j := j)
    idx D positive slack wide deep
  have paid : (N).Priced n θ (b₁+b₂) (6*C) :=
    priced ν d marks A₀ L₀ M₀ nn short fixed
      (fun z => dial_length G f g marker clock z.1.1) (fun z => link z.1.2) scale
  refine ⟨rfl,paid.linear width ?_,b₁+b₂,e,paid,saved,low⟩
  linarith only [large]

end Stage
end DistinctPressure.PacketGain
