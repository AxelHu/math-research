import CutOverlaps.HistoryProfileGate

/-! The entire long middle contributes a fixed number of boundary
levels, after choosing the separated law and the selectors. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {i b₀ : ℕ} (p : Sep D a) (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (L : Bool → Piece G) (T : Fin J → Piece G)

theorem core [NeZero J] (r : Ready p hol δ J)
    (size : ∀ s, Tail.charge D (Gate.link L T s) ≤ b₀) (B₀ L₀ M : ℕ) :
    ∀ᶠ n in atTop, Good D J δ ((B₀+6*M*L₀)*n) n n
      ((p.restart n B₀).ν.prod (Gate.law (p.restart n (2*L₀)) M J))
      (fun z => ((p.restart n B₀).piece z.1).join
        (Gate.word (p.restart n (2*L₀)) (Gate.link L T) M z.2)) := by
  let c := 3*extra p (2*L₀) + b₀ + fee D
  let d := 3*J + 2*extra p (2*L₀) + b₀
  filter_upwards [eventually_ge_atTop (extra p B₀ + (M*c+fee D)),
    eventually_ge_atTop (J+extra p B₀+M*(d+c))] with n width bill
  have h := gate _ _ r.nonneg (restarted p hol r n (2*L₀)) size M
  have g := (restarted p hol r n B₀).concat r.nonneg h
  rw [show B₀*n+M*(3*(2*L₀*n)) = (B₀+6*M*L₀)*n by ring] at g
  exact g.weaken r.nonneg width bill

variable {A B X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure B} [IsProbabilityMeasure μ]
    {U : A → Piece G} {V : B → Piece G}

variable {Y Z : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {γ : Measure X} [IsProbabilityMeasure γ] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {τ : Measure Z} [IsProbabilityMeasure τ]

local notation "OriginalLaw" => Measure.prod (Measure.prod (Measure.prod ν (Measure.prod μ γ)) ρ) τ
local notation "Outside" => Measure.prod (Measure.prod (Measure.prod ν μ) ρ) τ

theorem Good.middle (pos : 0 ≤ δ)
    {M : X → Piece G} (h : Good D J δ n c i γ M)
    (P Q : A → B → Y → Z → Piece G)
    (W : ((A × B × X) × Y) × Z → Piece G)
    (shape : ∀ i j x y z, W (((i,j,x),y),z) =
      (P i j y z).join ((M x).join (Q i j y z)))
    (first : ∀ i j y z, Tail.charge D (P i j y z) ≤ m)
    (last : ∀ i j y z, Tail.charge D (Q i j y z) ≤ e) :
    Good D J δ n (m+c+e) (m+i) (OriginalLaw) W := by
  let F := fun v : (((A × B) × Y) × Z) × X =>
    (P v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2).join
      ((M v.2).join (Q v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2))
  have ok : Good D J δ n (m+c+e) (m+i) ((Outside).prod γ) F := by
    apply Good.mix
    rintro ⟨⟨⟨i,j⟩,y⟩,z⟩
    exact h.surround pos _ _ (first i j y z) (last i j y z)
  refine ok.reindex (shuffle A B X Y Z) shuffle_weight ?_
  rintro ⟨⟨⟨i,j,x⟩,y⟩,z⟩
  exact shape i j x y z

end CutOverlaps.History.Profile
