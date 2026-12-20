import SliceOscillations.Distribution.LagLaw

/-! Uniform Cesàro convergence of equicontinuous families on compact
parameter spaces. The limit needs no separate continuity hypothesis. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.NetLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Averages.Maximal

variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem uniform {f : X → ℕ → ℝ} {L : X → ℝ}
    (e : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧
      ∀ x y : X, dist x y < r → ∀ k, |f x k - f y k| ≤ δ)
    (conv : ∀ x, Tendsto (avg (f x)) atTop (𝓝 (L x)))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, |avg (f x) n - L x| < ε := by
  obtain ⟨r,a,b⟩ := e (ε/3) (by positivity)
  let A := fun x : X => ball x r
  have cover : (univ : Set X) ⊆ ⋃ x, A x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self a⟩
  obtain ⟨s,net⟩ := isCompact_univ.elim_finite_subcover A (fun _ => isOpen_ball) cover
  have many : ∀ᶠ n in atTop, ∀ x ∈ s, dist (avg (f x) n) (L x) < ε/3 :=
    (eventually_all_finset s).mpr fun x _ => Metric.tendsto_nhds.mp (conv x) _ (by positivity)
  filter_upwards [many,eventually_gt_atTop 0] with n h hn x
  obtain ⟨y,m,u⟩ := mem_iUnion₂.mp (net (mem_univ x))
  have d := b x y u
  have lim : |L x - L y| ≤ ε/3 := by
    apply le_of_tendsto ((conv x).sub (conv y)).abs
    filter_upwards [eventually_gt_atTop 0] with k q
    exact AverageBound.uniform d q
  have v := h y m
  rw [Real.dist_eq] at v
  have q := AverageBound.uniform d hn
  rw [abs_lt]
  constructor <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp lim).1,
    (abs_le.mp lim).2,(abs_lt.mp v).1,(abs_lt.mp v).2]

theorem torus (F : X × Torus → ℝ) (c : Continuous F) (z : X → Torus)
    (q : Continuous z) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, |avg (fun j : ℕ => F (x,z x + j • Rotation.shift)) n -
      ErgodicMean.mean volume (fun t => F (x,t))| < ε := by
  let G := fun a : X × Torus => F (a.1,z a.1 + a.2)
  have t : Continuous G :=
    c.comp (continuous_fst.prodMk ((q.comp continuous_fst).add continuous_snd))
  refine uniform (f := fun x j => F (x,z x + j • Rotation.shift)) ?_ ?_ p
  · intro δ h
    obtain ⟨r,a,b⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous t) δ h
    refine ⟨r,a,fun x y d k => ?_⟩
    rw [← Real.dist_eq]
    apply le_of_lt
    apply b (a := (x,k • Rotation.shift)) (b := (y,k • Rotation.shift))
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact d
  exact fun x => LagLaw.sample (c.comp (continuous_const.prodMk continuous_id)) (z x)

end SliceOscillations.Orbit.NetLaw
