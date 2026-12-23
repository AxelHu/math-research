import CutOverlaps.PacketGainMapsSite

/-! Application of the derivative and short-list test to true
interval maps. The word at the representative point of each
exposed cell determines the common lower scale. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Probe Phase Decision Angles
namespace Probe
variable {Ω I Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [Fintype I] [Nonempty I] [Fintype Γ] [MeasurableSingletonClass Γ]
    {γ : Measure Γ} {ν : Measure unitInterval} {μ : Measure Ω}
    {W H O Q F : Cells Ω} {code : Ω → I}
    {lo hi N V B : ℕ} {C L b δ ω β : ℝ}
    (D : Distortion.Data G.map Line.segment)
    {s : Sampling μ (W.pair H) γ ν β} {g : Gate G.map s.screen.label N V C}
    {T : Set Ω} {J : Γ → Piece G}


variable [IsFiniteMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]
    {ε θ : ℝ} (a : Accuracy ε θ) (J : Γ → Piece G)
    {label : Cells Γ} {E : Set Ω}

theorem from_maps
    (big : 2 ≤ C) (large : 2*D.maximum ≤ C)
    (short_gate : ∀ i, (J i).cost ≤ V)
    (thin : ∀ i j, j ∈ label.atPoint i →
      ∀ t, dist ((J i).act t) ((J j).act t) ≤ period N)
    (bound : Budget D a C L N V B (Fintype.card I))
    (rich : ∀ y : unitInterval, (1-a.η)*N ≤
      entropy γ univ (scalar N (fun i => radial (deriv (J i).wordFun y))) label)
    (fresh : Fresh μ (W.pair H) γ ν)
    (live : 0 ≤ L) (rate : (2:ℝ)^L ≤ C)
    (lists : ShortTails ν Subtype.val N B a.β)
    (known : Indexing W code) (given : W.refines F) (read : O.refines H)
    (marked : MeasurableSet E) (rare : μ.real E ≤ 1/(Fintype.card I:ℝ))
    (u : Ω → I → Piece G)
    (start : V+N ≤ lo) (order : lo ≤ hi)
    (short : ∀ x, ω ≤ (u x (code x)).width)
    (small : 4*δ ≤ ω) (narrow : δ ≤ ω*period lo)
    (paid : (2*Fintype.card I)*C*b ≤ ω*period hi*period N)
    (near : ∀ x ∉ E, ∀ y ∈ (F.pair H).atPoint x, ∀ z ∈ (F.pair H).atPoint x, ∀ t,
      dist ((u x (code y)).act t) ((u x (code z)).act t) ≤ δ)
    (res : ∀ x ∉ E, ∀ y ∈ (F.pair H).atPoint x, ∀ z ∈ (F.pair H).atPoint x,
      dist ((u x (code y)).act 0) ((u x (code z)).act 0) ≤ period hi → z ∈ Q.atPoint y)
    (localize : ∀ x ∉ E, ∀ y ∈ (F.pair H).atPoint x, ∀ z ∈ (F.pair H).atPoint x,
      ω * mesh I hi ≤ dist ((u x (code z)).act 0) ((u x (code y)).act 0) →
      Localized (u x (code z)).wordFun (u x (code y)).wordFun L)
    (observed : ∀ x ∉ E, ∀ y ∈ (F.pair H).atPoint x, ∀ z ∈ (F.pair H).atPoint x,
      z ∈ O.atPoint y → (fresh.sample z).1 = (fresh.sample y).1 ∧
      dist (eval (u x (code y)) J (fresh.sample y))
        (eval (u x (code z)) J (fresh.sample z)) < b) :
    Observes μ W Q O F code ε 6 := by
  have cmax : D.maximum ≤ C := by linarith only [large,D.large]
  let gate := Stage.gate D J big cmax short_gate thin
  have pos : 0 ≤ C := by linarith only [big]
  have inside (y : unitInterval) : y.val ∈ Line.segment := y.property
  refine observe D a gate bound pos inside measurable_subtype_coe rich fresh
    live rate lists known given read marked rare ?_
  intro T cell
  by_cases bad : T ⊆ E
  · exact Or.inl bad
  obtain ⟨x,hx,valid⟩ := Set.not_subset.mp bad
  have eq := (F.pair H).eq_of_mem cell hx
  subst T
  exact Or.inr ⟨site_real D (J := J) (u x) x hx large start order (short x) small narrow paid
    (fun _ => rfl) (near x valid) (res x valid) (localize x valid) (observed x valid)⟩

end Probe
end DistinctPressure.PacketGain
