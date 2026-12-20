import SliceOscillations.Scalars.Geometry

/-! The multiplicative set controls every inclusion between positive
scaled supports. The order of the scalar parameters alone need not suffice. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Inclusion

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Proportions Scales Extreme Supports

variable {x : Torus} {y : ℝ}

theorem peak (h : Main.Good x y) :
    ∃ p ∈ upper.support, 0 < p.2 0 ∧ ∀ q ∈ upper.support, q.2 0 ≤ p.2 0 := by
  have pos : ∀ᵐ p ∂upper, 0 < p.2 0 := by
    have m : MeasurableSet {p : Space | 0 < p.2 0} :=
      measurableSet_lt measurable_const Score.value_meas
    refine (ae_map_iff measurable_graph.aemeasurable m).mpr ?_
    filter_upwards [Stationary.lift_ae Distribution.LengthLaw.pos] with t u
    simpa only [Tracks.graph,Proportions.first] using u
  obtain ⟨q,a,b⟩ := (pos.and (show ∀ᵐ p ∂upper, p ∈ upper.support from support_mem_ae)).exists
  have c : Continuous (fun p : Space => p.2 0) := (continuous_apply _).comp continuous_snd
  obtain ⟨p,m,d⟩ := (Geometry.maximal_compact h).exists_isMaxOn ⟨q,b⟩ c.continuousOn
  exact ⟨p,m,a.trans_le (d b),fun _ r => d r⟩

theorem necessary (h : Main.Good x y) {a b : ℝ} (pos : 0 ≤ b)
    (u : (fibre a).support ⊆ (fibre b).support) : a ≤ b := by
  obtain ⟨p,m,g,k⟩ := peak h
  rw [Geometry.exact_support h,Geometry.exact_support h] at u
  obtain ⟨q,r,s⟩ := u (mem_image_of_mem _ m)
  have e : b * q.2 0 = a * p.2 0 := congrArg (fun z : Space => z.2 0) s
  exact le_of_mul_le_mul_right (e.symm.trans_le (mul_le_mul_of_nonneg_left (k q r) pos)) g

theorem order (h : Main.Good x y) {a b : ℝ} (m : 0 ≤ a) (p : 0 < b) :
    (fibre a).support ⊆ (fibre b).support ↔ a/b ∈ universal := by
  constructor
  · intro t
    have u := necessary h p.le t
    rw [Geometry.exact_support h,Geometry.exact_support h] at t
    refine (criterion isClosed_support).mpr
      ⟨⟨div_nonneg m p.le,(div_le_one p).mpr u⟩,fun z hz => ?_⟩
    obtain ⟨w,r,e⟩ := t (mem_image_of_mem _ hz)
    suffices w = dilate (a/b) z by rwa [← this]
    have eqphase := congrArg Prod.fst e
    refine Prod.ext eqphase (funext fun i => ?_)
    have eq : b * w.2 i = a * z.2 i := congrArg (fun q : Space => q.2 i) e
    change w.2 i = a/b * z.2 i
    rw [div_mul_eq_mul_div,← eq,mul_div_cancel_left₀ _ p.ne']
  intro t
  rw [Geometry.exact_support h,Geometry.exact_support h]
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨_,((criterion isClosed_support).mp t).2 hz,?_⟩
  rw [← product,mul_div_cancel₀ _ p.ne']

theorem strict (h : Main.Good x y) {c : ℝ} (a : c ∈ universal) (p : 0 < c) (q : c < 1)
    (n : ℕ) : (fibre (c^(n+1))).support ⊂ (fibre (c^n)).support := by
  refine ⟨Geometry.nested h a n,fun u => ?_⟩
  have g := necessary h (pow_pos p (n+1)).le u
  rw [pow_succ] at g
  exact g.not_gt (mul_lt_of_lt_one_right (pow_pos p n) q)

end SliceOscillations.Scalars.Inclusion
