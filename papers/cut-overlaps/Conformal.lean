import CutOverlaps

/-!
# Conformal systems on generalized spheres

Theorems 1.4.1–1.4.4 of *Exact overlaps and dimension for stationary
measures and conformal attractors*. Start with the maps on the ambient
sphere. Here `none` is infinity. A spherical span records the linear
span of their light-cone representatives.

The full and intrinsic conclusions include the pressure limits,
uniqueness of their zeros and all four set dimensions. The explicit
measure checks below expose the direction of absolute continuity.
The low-order statement instead uses a positive one-sided reference
law and its block condition. It does not require stationarity.
In the common fixed point case see `Exterior.Report.orders` and
`Exterior.Report.sets`. Both suprema are unchanged if each trial
uses words of a single letter-count vector, with a prescribed
lower bound on the length. See `Exterior.Report.balanced_orders`
and `Exterior.Report.balanced_sets`.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts Module
open CutOverlaps CutOverlaps.Lorentz

namespace ConformalCheck

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
variable {A : Type v} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Ω : Set E} {o : E} {g : A → Option E → Option E}
    (op : IsOpen Ω) (ho : o ∈ Ω) (mob : ∀ i, Mobius (g i))
    (finite : ∀ i x, x ∈ Ω → g i (some x) ≠ none)
    (compact : ∀ i, IsCompact (closure (evaluate (g i) '' Ω)))
    (inner : ∀ i, closure (evaluate (g i) '' Ω) ⊆ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)

include op ho mob finite compact inner moves

/-- Theorem 1.4.1. See `FullConclusion.measure` and `FullConclusion.sets`. -/
theorem full (span : hull (attractor g o) = ⊤) : FullConclusion g o :=
  OpenFamily.full_dimension ⟨op,⟨o,ho⟩,mob,finite,compact,inner⟩ ho moves span

/-- Theorem 1.4.2. The code on all lengths is `OpenFamily.all_lengths`. -/
theorem intrinsic : IntrinsicConclusion Ω g o :=
  OpenFamily.intrinsic_dimension ⟨op,⟨o,ho⟩,mob,finite,compact,inner⟩ ho moves

/-- Theorem 1.4.3. The single conclusion records both variational
principles, the weighted pressure and its dual, and the limit of
the actual grid sums at arbitrary real resolutions. -/
theorem low_order (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ]
    (h : Spectrum.LS ρ) {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    LowOrderConclusion Ω g o ρ h q :=
  (intrinsic op ho mob finite compact inner moves).orders ρ h hq sq

omit moves in
/-- Theorem 1.4.4. The report uses the original grid on the attractor
and computes each trial in its own affine span after conjugacy. -/
theorem exterior {ζ : Option E} (outside : ζ ∉ some '' Ω) (fix : ∀ i, g i ζ = ζ) :
    ∃ (c : Exterior.Relocation Ω g ζ) (z : Exterior.Stage c.F c.r (c.moved o))
      (D : Spectrum.Prefix.Trial A → ℝ), Exterior.Report c o z D :=
  OpenFamily.exterior ⟨op,⟨o,ho⟩,mob,finite,compact,inner⟩ ho outside fix

variable (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ i : ℤ, μ.map (shift i) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i})

include positive

theorem full_measure (span : hull (attractor g o) = ⊤) :
    let p : Process A := ⟨μ,inferInstance,stat,cut⟩
    Ball.Hausdorff (μ.map (code g o))
      (min (finrank ℝ E : ℝ) (rateOf (action g) p / lyapunov g o p)) :=
  ((full op ho mob finite compact inner moves span).measure
    ⟨μ,inferInstance,stat,cut⟩ positive).2.2.2

theorem restricted_measure :
    let p : Process A := ⟨μ,inferInstance,stat,cut⟩
    let K := attractor g o
    ∃ h : A → Function.End (sphere (hull K)),
      (∀ i x, (h i x).val = g i x) ∧
      Ball.Hausdorff (μ.map (code g o))
        (min (dimension K : ℝ) (rateOf h p / lyapunov g o p)) := by
  obtain ⟨h,acts,formula⟩ := (intrinsic op ho mob finite compact inner moves).measure
  exact ⟨h,acts,(formula ⟨μ,inferInstance,stat,cut⟩).2.2.2 positive⟩

#print axioms full
#print axioms intrinsic
#print axioms low_order
#print axioms exterior
#print axioms Exterior.Report.balanced_orders
#print axioms Exterior.Report.balanced_sets
#print axioms full_measure
#print axioms restricted_measure
#print axioms OpenFamily.all_lengths
#print axioms OpenFamily.quadric_dense
#print axioms OpenFamily.affine_dense
#print axioms Spectrum.independent_ls
#print axioms Spectrum.ls_of_quasi

end ConformalCheck
