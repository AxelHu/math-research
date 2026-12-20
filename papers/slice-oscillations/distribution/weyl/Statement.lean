import SliceOscillations.Weyl

/-! Every start cutoff and lag cutoff may depend on the window length.
In all statements the choice of test follows the choice of observation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Weyl.Statement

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

def l (z : Torus) := volume.real (N (e z))


def base : Measure Torus := ((volume : Measure Torus) univ)⁻¹ • volume

def graph (c : ℝ) (z : Torus) : Space := (z,fun j => c * l (turn j z))

def permitted (x : Torus) (y : ℝ) :=
  {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ ∀ᵐ z ∂base, graph c z ∈ X x y}

def profile (F : Space → ℝ) (c : ℝ) := ∫ z, F (graph c z) ∂base

def block (u : ℕ → ℝ) (s n : ℕ) :=
  (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, u (i+s)

def values (u : ℕ → ℝ) (s n : ℕ) := (fun t => block u t n) '' Ici s

def fills (u : ℕ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ ∀ ε > 0, ∀ᶠ n in atTop,
    (∀ s, block u s n ∈ Ioo (a-ε) (b+ε)) ∧
    ∀ L : ℕ, ∀ z ∈ Icc a b, ∃ s ≥ L, |block u s n - z| < ε

def observe (x : Torus) (y : ℝ) (F : Space → ℝ) (i : ℕ) :=
  F (advance i (x,a x y))

def increment (u : ℕ → ℝ) (k i : ℕ) := (u (i+k) - u i)^2

def mean := ∫ z, l z ∂base

def covariance (t : Torus) := ∫ z, (l z-mean)*(l (z+t)-mean) ∂base

def cost (k : ℕ) := 2*(covariance 0 - covariance (k • Rotation.shift))

def second := ∫ z, (l z)^2 ∂base

def moving (u : ℕ → ℝ) (n L K : ℕ) (δ : ℝ) :=
  {r | ∃ s ≥ L, ∃ k ≥ K, dist (k • Rotation.shift) 0 < δ ∧ r = block (increment u k) s n}

def fixedCosts (K : ℕ) (δ : ℝ) :=
  {r | ∃ k ≥ K, dist (k • Rotation.shift) 0 < δ ∧ r = cost k}

theorem hull (x : Torus) (y : ℝ) : X x y = Paths.Order.actual x y := by
  ext p
  exact ⟨fun ⟨_,h,c⟩ => Paths.Limits.enters h c,fun m => Paths.Limits.extract m⟩

theorem scales (x : Torus) (y : ℝ) : permitted x y = Optimal.scales x y := by
  rw [permitted,hull]
  rfl

theorem extrema : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ F : Space → ℝ, Continuous F →
      ∃ c ∈ permitted x y, ∃ d ∈ permitted x y,
        (∀ r ∈ permitted x y, profile F r ∈ Icc (profile F c) (profile F d)) ∧
        fills (observe x y F) (profile F c) (profile F d) ∧
        ∀ L : ℕ → ℕ,
          Tendsto (fun n => sInf (values (observe x y F) (L n) n)) atTop (𝓝 (profile F c)) ∧
          Tendsto (fun n => sSup (values (observe x y F) (L n) n)) atTop (𝓝 (profile F d)) := by
  filter_upwards [Paths.Main.typical] with θ a'
  filter_upwards [a'] with y h x F f
  rw [scales]
  exact Main.extrema h f

theorem radial : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ F : Space → ℝ, Continuous F →
      (∀ z, ∀ c ∈ Icc (0:ℝ) 1, F (graph c z) ∈ Icc (F (z,0)) (F (z,fun i => l (turn i z)))) →
      fills (observe x y F) (∫ z, F (z,0) ∂base) (∫ z, F (z,fun i => l (turn i z)) ∂base) := by
  filter_upwards [Paths.Main.typical] with θ b
  filter_upwards [b] with y h x F f m
  exact Radial.all h f m

theorem filters : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ d : ℕ, ∀ j : Fin d → ℕ, ∀ w : Torus → Fin d → ℝ, Continuous w →
    ∀ r : ℝ, 0 < r →
      let u := fun n => |∑ i, w (turn n x) i * a x y (n+j i)| ^ r
      let V := ∫ z, |∑ i, w z i * l (turn (j i) z)| ^ r ∂base
      fills u 0 V ∧ ∀ L : ℕ → ℕ,
        Tendsto (fun n => sSup (values u (L n) n)) atTop (𝓝 V) := by
  filter_upwards [Paths.Main.typical] with θ b
  filter_upwards [b] with y h x d j w f r g
  have input : Windows.sequence (Optimal.start x y) (Filters.test j w r) =
      (fun n => |∑ i, w (turn n x) i * a x y (n+j i)| ^ r) := by
    funext n
    simp only [Windows.sequence,Filters.test,Filters.linear,Optimal.start,Paths.Tracks.move]
    rfl
  have output : Radial.angular (Filters.test j w r) =
      ∫ z, |∑ i, w z i * l (turn (j i) z)| ^ r ∂base := by
    simp only [Radial.angular,Filters.test,Filters.linear,Paths.Tracks.graph]
    rfl
  have t := Filters.all h j f g
  have b' := Envelope.upper t
  unfold Exact.Range Windows.mean at t
  rw [input,output] at t b'
  exact ⟨t,b'⟩

theorem cost_formula (k : ℕ) : cost k = Differences.cost k := by
  simp only [cost,covariance,mean,show base = Paths.Stationary.base by rfl,Paths.Stationary.mean]
  rfl

theorem fixed : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ k, fills (increment (a x y) k) 0 (cost k) ∧ ∀ L : ℕ → ℕ,
      Tendsto (fun n => sSup (values (increment (a x y) k) (L n) n)) atTop (𝓝 (cost k)) := by
  filter_upwards [Paths.Main.typical] with θ b
  filter_upwards [b] with y h x k
  rw [cost_formula]
  have t := Differences.exact h k
  unfold Exact.Range Windows.mean at t
  rw [Differences.sequence] at t
  exact ⟨t,Differences.upper h k⟩

theorem return_times : (∀ k : ℕ, 0 < k → 0 < cost k) ∧
    ∀ ε > 0, ∃ M, ∀ r : ℕ, ∃ k, r ≤ k ∧ k ≤ r+M ∧ cost k < ε := by
  simp only [cost_formula]
  exact ⟨fun _ => Differences.positive,fun _ => Differences.many⟩

theorem second_pos : 0 < second :=
  Moments.positive.trans_eq Moments.moment_eq

theorem pairing : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ n : ℕ, 0 < n → ∀ b < second, ∀ δ > 0, ∀ z : Torus, ∀ L K : ℕ,
      ∃ s ≥ L, ∃ k ≥ K, dist (k • Rotation.shift) z < δ ∧
        b < block (increment (a x y) k) s n := by
  filter_upwards [Paths.Main.typical] with θ c
  filter_upwards [c] with y h x n t b v δ d z L K
  exact Pairing.realize h t (v.trans_eq Moments.moment_eq.symm) d z L K

theorem separation : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    ∀ L K : ℕ → ℕ, ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => sSup (fixedCosts (K n) (δ n))) atTop (𝓝 0) ∧
      Tendsto (fun n => sSup (moving (a x y) n (L n) (K n) (δ n))) atTop (𝓝 second) := by
  filter_upwards [Paths.Main.typical] with θ c
  filter_upwards [c] with y h x L K δ d t
  simp only [fixedCosts,cost_formula]
  have u := Nonuniform.optimized h L K d t
  rw [Moments.moment_eq] at u
  exact ⟨Nonuniform.fixed K d t,u⟩

def take (d : ℕ) (p : Space) : Torus × (Fin d → ℝ) := (p.1,fun i => p.2 i)

theorem frames : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    let x := (θ : Torus)
    let H := closure (range fun n => advance n (x,a x y))
    ∀ d : ℕ, ∀ ε > 0, ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ p ∈ H,
      (∑ i ∈ Finset.range n, dist (take d (advance i p)) (take d (advance (i+k) p))) ≤ n * ε := by
  filter_upwards [Paths.Main.typical] with θ c
  filter_upwards [c] with y h x H d ε b
  exact FrameReturns.all h d b

#print axioms hull
#print axioms scales
#print axioms extrema
#print axioms radial
#print axioms filters
#print axioms cost_formula
#print axioms fixed
#print axioms return_times
#print axioms second_pos
#print axioms pairing
#print axioms separation
#print axioms frames

end SliceOscillations.Weyl.Statement
