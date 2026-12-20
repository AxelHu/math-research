import SliceOscillations.Strips.Samples

/-! The inequalities are closed under pointwise limits. In particular no record can contain both a zero coordinate and a positive coordinate. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Records

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Samples Distribution Paths

structure Controlled (a : ℕ → ℝ) : Prop where
  nonnegative (n : ℕ) : 0 ≤ a n
  lower (n k : ℕ) : q^k * a n ≤ a (n+k)
  upper (n k : ℕ) : a (n+k) ≤ factor k * a n
  two (n : ℕ) : a (n+2) ≤ (52 * q^2) * a n

theorem actual {x : Torus} {y : ℝ} {p : Tracks.Space} (h : p ∈ Paths.Order.actual x y) :
    Controlled p.2 := by
  obtain ⟨s,_,c⟩ := Limits.extract (x := x) (a := CountLaw.sample (e x) y) h
  have u (i : ℕ) : Tendsto (fun j => CountLaw.sample (e x) y (s j + i)) atTop (𝓝 (p.2 i)) :=
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp c
  refine ⟨fun i => ge_of_tendsto (u i) (Eventually.of_forall fun _ => Samples.nonnegative _ _ _),
    fun i k => ?_,fun i k => ?_,fun i => ?_⟩
  · apply le_of_tendsto_of_tendsto ((u i).const_mul (q^k)) (u (i+k))
    exact Eventually.of_forall fun j => by
      simp only [← Nat.add_assoc]
      exact Samples.lower _ _ _ _
  · apply le_of_tendsto_of_tendsto (u (i+k)) ((u i).const_mul (factor k))
    exact Eventually.of_forall fun j => by
      simp only [← Nat.add_assoc]
      exact Samples.upper _ _ _ _
  apply le_of_tendsto_of_tendsto (u (i+2)) ((u i).const_mul (52*q^2))
  exact Eventually.of_forall fun j => by
    simp only [← Nat.add_assoc]
    exact Samples.two _ _ _

theorem zero_iff {a : ℕ → ℝ} (h : Controlled a) (i : ℕ) : a i = 0 ↔ a = 0 := by
  constructor
  · intro z
    have t := h.lower 0 i
    rw [zero_add,z] at t
    have r : a 0 ≤ 0 := nonpos_of_mul_nonpos_right t (by unfold q; positivity)
    funext k
    have u := h.upper 0 k
    rw [zero_add,le_antisymm r (h.nonnegative 0),mul_zero] at u
    exact le_antisymm u (h.nonnegative k)
  rintro rfl
  rfl

theorem split {a : ℕ → ℝ} (h : Controlled a) : a = 0 ∨ ∀ i, 0 < a i := by
  by_cases b : a = 0
  · exact Or.inl b
  exact Or.inr fun i => lt_of_le_of_ne (h.nonnegative i)
    (Ne.symm (mt (zero_iff h i).mp b))

theorem one {a : ℕ → ℝ} (h : Controlled a) (i : ℕ) : a (i+1) ≤ (13*q)*a i := by
  have t := h.upper i 1
  have p := Rate.pos
  rw [factor,pow_one,show 13 / Rate.base * (q * Rate.base) = 13*q by field_simp] at t
  exact t

end SliceOscillations.Strips.Records
