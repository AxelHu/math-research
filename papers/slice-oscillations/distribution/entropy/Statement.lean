import SliceOscillations.Entropy

/-! The first four statements apply to arbitrary viewed orbits. The
remaining statements specialize to the actual rotating fibre records. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Entropy.Statement

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

abbrev Space := Torus × (ℕ → ℝ)

def a (x : Torus) (y : ℝ) (n : ℕ) :=
  (125/169:ℝ)^n * GPBranchCount.count (e x) y univ n /
    ((sigma (e x)).rnDeriv volume y).toReal

def turn (n : ℕ) (x : Torus) := x + n • Rotation.shift

def advance (n : ℕ) (p : Space) : Space := (turn n p.1,fun j => p.2 (n+j))

def X (x : Torus) (y : ℝ) : Set Space :=
  {p | ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
    Tendsto (fun j => advance (s j) (x,a x y)) atTop (𝓝 p)}

def H (x : Torus) (y : ℝ) := closure (range fun n => advance n (x,a x y))

open Dynamics Uniformity

theorem budget {Q : Type*} [PseudoMetricSpace Q] (u : ℕ → Q) (k n : ℕ) {δ : ℝ} (a : 0 < δ) :
    δ * (∑ i ∈ Finset.range n, Drift.cost u k δ i) ≤
      δ * (k+1:ℝ) + ∑ i ∈ Finset.range n, dist (u i) (u (k+1+i)) :=
  Budget.total u k n a

theorem coding {Q A : Type*} [PseudoMetricSpace Q] {f : Q → A} {u v : ℕ → Q}
    {k n : ℕ} {δ : ℝ} (a : 0 < δ)
    (b : ∀ i j, f (u i) = f (v j) → dist (u i) (v j) ≤ δ)
    (h : Coding.word f u k n δ = Coding.word f v k n δ) :
    ∀ i < n, dist (u i) (v i) < 3*δ :=
  Coding.close a b h

theorem count {A : Type*} [Fintype A] {n : ℕ} {γ ρ : ℝ} (p : 0 < γ)
    (S : Finset (Fin n → Option A))
    (h : ∀ u ∈ S, Weights.score u ≤ ρ*n) :
    (S.card:ℝ) ≤ Real.exp ((Fintype.card A * Real.exp (-γ) + γ*ρ) * n) :=
  Weights.count p S h

theorem criterion {W : Type*} [UniformSpace W] {T : W → W} {F : Set W}
    (a : MapsTo T F F) (e : F.Nonempty)
    {Q : ℕ → Type*} [∀ d, PseudoMetricSpace (Q d)] (f : ∀ d, W → Q d)
    (h : ∀ U ∈ 𝓤 W, ∃ d, IsCompact (f d '' F) ∧
      (∀ ε > 0, ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ x ∈ F,
        (∑ i ∈ Finset.range n, dist (f d (T^[i] x)) (f d (T^[i+k] x))) ≤ n * ε) ∧
      ∃ δ > 0, ∀ x y, dist (f d x) (f d y) < 3*δ → (x,y) ∈ U) :
    coverEntropy T F = 0 :=
  Criterion.zero a e f h

theorem history : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    coverEntropy (advance 1) (H (θ:Torus) y) = 0 := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  exact Main.all h

theorem hull (x : Torus) (y : ℝ) : X x y = Paths.Order.actual x y := by
  ext p
  exact ⟨fun ⟨_,h,c⟩ => Paths.Limits.enters h c,fun m => Paths.Limits.extract m⟩

theorem limits : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    coverEntropy (advance 1) (X (θ:Torus) y) = 0 := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h
  rw [hull]
  exact Main.limits h

theorem subsets : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    ∀ F ⊆ H (θ:Torus) y, F.Nonempty → coverEntropy (advance 1) F = 0 := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h F s e
  exact Main.subset h s e

theorem restrictions : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    ∀ F ⊆ H (θ:Torus) y, F.Nonempty → ∀ m : MapsTo (advance 1) F F,
      coverEntropy (m.restrict (advance 1) F F) univ = 0 := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h F s e m
  exact Main.restrict h s e m

def take (d : ℕ) (p : Space) : Torus × (Fin d → ℝ) := (p.1,fun i => p.2 i)

theorem thin : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    ∀ d : ℕ, ∀ ε > 0, ∀ ρ > 0, ∀ᶠ n : ℕ in atTop, ∀ s m : ℕ,
      ∀ p : (Fin m → Bool) → Space, (∀ b, p b ∈ H (θ:Torus) y) →
        (∀ b c, b ≠ c → ∃ i < n,
          ε ≤ dist (take d (advance (s+i) (p b))) (take d (advance (s+i) (p c)))) →
          (m:ℝ) ≤ ρ*n := by
  filter_upwards [Paths.Main.typical] with θ a
  filter_upwards [a] with y h d ε e ρ r
  exact Thin.thin h d e r

#print axioms budget
#print axioms coding
#print axioms count
#print axioms criterion
#print axioms history
#print axioms hull
#print axioms limits
#print axioms subsets
#print axioms restrictions
#print axioms thin

end SliceOscillations.Entropy.Statement
