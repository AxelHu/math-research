import BarrierFronts

/-!
The first two statements concern a walk with an arbitrary law on a
measurable space. No counting or density hypothesis is made. The
next two examples concern the differential equations. The final
example states the extra assumptions needed on conditional tree laws.
-/

namespace BarrierFrontStatements

open BarrierFronts BarrierFronts.Periodic Real MeasureTheory Set Filter

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

example (D : Law μ) {W U : ℝ} (hw : 0 < W) (hu : 0 ≤ U) (n : ℕ) (x : ℝ) :
    ((Measure.pi (fun _ : Fin n ↦ μ)).real {w | D.stays W n x w})^2 ≤
      (1-(π/(W+1+8*U))^2 *
        (D.moment U 0 * D.moment U 2 - D.moment U 1 ^ 2)) ^ n * (W+1) :=
  D.probability_bound hw hu n x

example (D : Law μ) {W U : ℝ} (hw : 0 < W) (hu : 0 < U)
    (hs : Integrable (fun z ↦ D.X z ^ 2) μ) (hm : ∫ z, D.X z ∂μ = 0)
    (n : ℕ) (x : ℝ) :
    ((Measure.pi (fun _ : Fin n ↦ μ)).real {w | D.stays W n x w}) ^ 2 ≤
      exp (-((π/(W+1+8*U))^2 * (D.second - D.tail U - 2*(D.second/U)^2)) * n) *
        (W+1) :=
  D.tail_bound hw hu hs hm n x

example {U p v : ℝ → ℝ} {t κ B lam q v' : ℝ} (ht : 0 < t)
    (hu : HasDerivAt U ((1-κ*B-lam-U (log t)^2)/2) (log t))
    (hp : HasDerivAt p (-(U (log t) * p (log t))) (log t))
    (hv : HasDerivAt v v' (log t)) :
    t^2 * (2 * deriv (Periodic.lift U p v) t +
        Periodic.lift U p v t ^ 2 + κ * ((B+q)/t^2)) =
      -lam + 2*p (log t)*v' + p (log t)^2 * v (log t)^2 + κ*q :=
  ground_identity ht hu hp hv

example (r : Periodic.Control) {u v p b : ℝ → ℝ}
    (hu : ∀ z, HasDerivAt u ((b z-p z*u z^2)/2) z)
    (hv : ∀ z, HasDerivAt v ((b z-p z*v z^2)/2) z)
    (hp : ∀ z, 0 ≤ p z) (hgap : ∀ z, u z ≤ v z)
    (ha : ∀ z, 4*r.a ≤ r.ε*p z*(v z-u z)) :
    ∀ᵐ z ∂volume,
      2 * deriv (mix u v r.transition) z + p z * mix u v r.transition z ^ 2 - b z ≤
        -(p z * r.ε * r.γ z * (v z-u z)^2)/2 :=
  r.slow_margin hu hv hp hgap ha

example {ι : Type*} [LinearOrder ι] (ℱ : Filtration ℕ m) (hℱ : (⨆ n, ℱ n) = m)
    {S G : ι → Set Ω} (hs : ∀ c, MeasurableSet (S c))
    (hg : ∀ c, MeasurableSet (G c))
    (h : ∀ b d, b < d → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ᵐ z ∂μ, PositionedTrials c
        (probabilityGiven μ ℱ (S d) n z) (probabilityGiven μ ℱ (G b) n z)) :
    {b | 0 < μ (S b \ G b)}.Countable :=
  countable_from_positions ℱ hℱ hs hg h

end BarrierFrontStatements
