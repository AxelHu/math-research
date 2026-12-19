import SemifieldMarkers

/-! The finite graph inequality with the mixing-density lower bound
isolated as the one statistical input. The target comprises actual common
nonzero graph differences with both pairs monochromatic. -/

open SemifieldMarkers.FiniteGeometry SemifieldMarkers.Progressions

variable {k U V Z W : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]
  [AddCommGroup W] [Module k W] [Finite U] [Finite V] [Finite W]
  [FiniteDimensional k V] [FiniteDimensional k W]
  {p a b t s L u : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [Module (ZMod p) V]
  [IsScalarTower (ZMod p) k V]

example (g : Graphs k U V Z W) (cfg : Marking (k := k) (U := U) (V := V) p a b t s L)
    (d : ℕ) (hTheta : ∀ i, (cfg.Theta i).totalDegree ≤ d)
    (hPsi : ∀ i, (cfg.Psi i).totalDegree ≤ d) (hu : 1 ≤ u) (hub : u ≤ b)
    (δ : ℚ) (hGood : (Fintype.card (Directions g.H) : ℚ)*(Nat.card U : ℚ)*δ ≤
      (Nat.card (GoodCentre g cfg) : ℚ)) :
    ((Nat.card g.H : ℚ)-1)*(Nat.card U : ℚ)/((p:ℚ)^u-1) *
      (δ - (L:ℚ)*((progressionCap p u (d*(2*t+s)) : ℚ)/(p:ℚ)^u)) ≤
        (Nat.card (Common g cfg) : ℚ) :=
  finite_graph_bound_of_density g cfg d hTheta hPsi hu hub δ hGood
