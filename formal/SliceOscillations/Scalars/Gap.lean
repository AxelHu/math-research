import SliceOscillations.Scalars.Supports

/-! There is a gap immediately below the maximal scale in the common
support, or every scale is admitted. Any interior scale generates infinitely many. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Gap

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Stationary Scales Supports

theorem powers {c : ℝ} (m : c ∈ universal) (n : ℕ) : c^n ∈ universal := by
  induction n with
  | zero => rw [pow_zero]; exact Supports.one
  | succ n ih =>
    rw [pow_succ]
    exact Supports.multiply isClosed_support ih m

theorem near {c : ℝ} (m : c ∈ universal) (q : 0 < c) (b : c < 1)
    {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ universal, dist t z ≤ 1-c := by
  by_cases h : t = 0
  · obtain ⟨n,s⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr b) b
    refine ⟨c^n,powers m n,?_⟩
    rw [h,Real.dist_eq,zero_sub,abs_neg,abs_of_pos (pow_pos q n)]
    exact s.le
  obtain ⟨n,a,l⟩ := exists_nat_pow_near_of_lt_one (lt_of_le_of_ne p.1 (Ne.symm h)) p.2 q b
  refine ⟨c^n,powers m n,?_⟩
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)]
  have e : c^n ≤ 1 := (powers m n).1.2
  have r := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr b.le)
  rw [pow_succ] at a
  linarith

theorem alternative :
    universal = Icc 0 1 ∨ ∃ δ ∈ Ioo (0:ℝ) 1, ∀ c ∈ universal, c < 1 → c ≤ δ := by
  by_cases h : ∀ δ ∈ Ioo (0:ℝ) 1, ∃ c ∈ universal, δ < c ∧ c < 1
  · left
    refine Subset.antisymm (fun _ m => m.1) fun t p => ?_
    apply Supports.compact.isClosed.closure_subset_iff.mpr (Subset.refl universal)
    refine Metric.mem_closure_iff.mpr fun ε a => ?_
    let δ := max (1/2:ℝ) (1-ε)
    have d : δ ∈ Ioo (0:ℝ) 1 := by
      exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith)⟩
    obtain ⟨c,m,g,b⟩ := h δ d
    obtain ⟨z,u,r⟩ := near m (d.1.trans g) b p
    have l : 1-ε < c := lt_of_le_of_lt (le_max_right _ _) g
    exact ⟨z,u,r.trans_lt (by linarith)⟩
  right
  push Not at h
  obtain ⟨δ,d,b⟩ := h
  exact ⟨δ,d,fun c m p => le_of_not_gt fun a => p.not_ge (b c m a)⟩

theorem all_scales {x : Torus} {y : ℝ} (h : Main.Good x y)
    (u : universal = Icc 0 1) : allowed (Order.actual x y) = Icc 0 1 :=
  Subset.antisymm (fun _ m => m.1) (u ▸ Supports.contained h)

end SliceOscillations.Scalars.Gap
