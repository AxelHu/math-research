import SliceOscillations.Scalars.Descendants

/-! All translated times are lifted using one and the same observation
sequence. The law retained here consists of scalar measures only. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Residual

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Transfer.Affine Atoms Bounds Descendants

def candidates (v : Circle) (k : ℕ) (η : Measure ℝ) : Measure ℝ :=
  weight k • ∑ w : Word k, η.map (Branches.inverse v w)

def direction (x : Torus) (n : ℕ) := e (Paths.Tracks.turn n x)

theorem shift (x : Torus) (i k : ℕ) :
    direction x (i+k) = direction x i * spin k := by
  rw [direction,← Paths.Tracks.turn_add]
  exact Rotation.step _ _

theorem identify {μ : FiniteMeasure Space} {x : Torus}
    (b : ∀ᵐ a ∂(μ : Measure Space), a.1 = x) (k : ℕ) :
    (Descendants.extend k μ : Measure ℝ) = candidates (e x) k (output μ) := by
  ext A m
  rw [Descendants.evaluate _ _ m,candidates,Measure.smul_apply,smul_eq_mul,
    Measure.finset_sum_apply,weight]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Phase.reduce w b]
  exact (Measure.map_apply (Descendants.continuous w).measurable m).symm

structure Lift (p : Paths.Tracks.Space) (η : ℕ → Measure ℝ) : Prop where
  finite : ∀ i, IsFiniteMeasure (η i)
  mass : ∀ i, (η i).real univ = p.2 i
  inside : ∀ i, ∀ᵐ z ∂η i, z ∈ N (direction p.1 i)
  bound : ∀ i, η i ≤ volume
  chain : ∀ i k, η (i+k) ≤ candidates (direction p.1 i) k (η i)

theorem follows {z : Space} {s : ℕ → ℕ} {μ ν : FiniteMeasure Space} {x : Torus}
    {k : ℕ} (a : ∀ᵐ b ∂(μ : Measure Space), b.1 = x)
    (u : Tendsto (fun j => cloud z (s j)) Weak.along (𝓝 μ))
    (t : Tendsto (fun j => cloud z (s j + k)) Weak.along (𝓝 ν)) :
    output ν ≤ candidates (e x) k (output μ) := by
  rw [← identify a k]
  have v := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ t continuous_snd
  exact Weak.dominated v (Descendants.weak k u) (fun j => Descendants.upper z (s j) k)

theorem exists_lift {x : Torus} {y : ℝ} {p : Paths.Tracks.Space}
    (h : Visits.LocalControl.Admissible (e x) y) (m : p ∈ Paths.Order.actual x y) :
    ∃ η, Lift p η := by
  let z : Space := (x,y)
  obtain ⟨s,t,c⟩ := Paths.Limits.extract (x := x) (p := p)
    (a := Distribution.CountLaw.sample (e x) y) m
  let l (i j : ℕ) := s j + i
  choose μ q u using fun i => Atoms.select (z := z) h (l i)
  have angle (i : ℕ) : ∀ᵐ a ∂(μ i : Measure Space), a.1 = Paths.Tracks.turn i p.1 := by
    refine Phase.angle (z := z) (s := l i) (u i) ?_
    have v := ((Paths.Tracks.continuous_turn i).tendsto _).comp
      ((continuous_fst.tendsto p).comp (c.mono_left Weak.late))
    simp only [comp_def,Paths.Tracks.trace,Paths.Tracks.move,Paths.Tracks.turn_add] at v
    exact v
  refine ⟨fun i => output (μ i),?_⟩
  refine ⟨fun i => finite_output (μ i),?_,?_,?_,?_⟩
  · intro i
    refine Phase.size (z := z) (s := l i) (u i) ?_
    exact (((continuous_apply i).comp continuous_snd).tendsto p).comp (c.mono_left Weak.late)
  · exact fun i => Phase.supported (q i) (angle i)
  · intro i
    refine Bounds.le_volume (z := z) (s := l i) h ?_ (u i)
    exact ((tendsto_add_atTop_nat i).comp t).mono_left Weak.late
  intro i k
  refine follows (z := z) (s := l i) (angle i) (u i) ?_
  simpa only [l,Nat.add_assoc] using u (i+k)

end SliceOscillations.Scalars.Residual
