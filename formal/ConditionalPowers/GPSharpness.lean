import ConditionalPowers.GPAllDirections
import ConditionalPowers.SharpExactExamples
import ConditionalPowers.SharpStarSingular

/-! The fixed 169-map source supplies its own endpoint input. -/

noncomputable section
namespace ConditionalPowers.GPSharpness

open Set MeasureTheory Filter
open scoped ENNReal
open GaussianPins OriginalSharpGP OriginalGPDarkLaw OriginalGPRotations
  OriginalChartStrictness SharpLocalClock SharpExactExamples FibreMeasure

theorem exponent_le : exponent ≤ 2 := by
  unfold exponent
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 125))]
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 169)
    (by norm_num : (169 : ℝ) ≤ 125^2)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

def test : Bool → Submodule ℝ ℂ
  | false => ⊥
  | true => ⊤

def cost : Bool → ℝ
  | false => exponent
  | true => 0

/-- The two invariant subspaces and their actual costs realize the
projection labels of the given planar source. -/
def clock : OriginalSharpPaper.ClockData Bool where
  V := test
  cost := cost
  whole := true
  wholeSpace := rfl
  wholeCost := rfl
  nonneg := by
    intro i
    cases i
    · exact zero_le_one.trans OriginalGPDarkLaw.big.le
    exact le_rfl
  invariant := by
    intro i
    cases i <;> simp [test,wStable]
  identity := by
    intro i
    cases i
    · simp [test,cost]
    have eq : Module.finrank ℝ (⊤ : Submodule ℝ ℂ) = 2 :=
      (finrank_top ℝ ℂ).trans Complex.finrank_real_complex
    change exponent ≤ (Module.finrank ℝ (⊤ : Submodule ℝ ℂ) : ℝ) + 0
    rw [eq,add_zero]
    exact_mod_cast exponent_le
  label := fun _ => 1
  exact_label := GPAllDirections.line
  lower := by
    intro v i
    cases i
    · exact OriginalGPDarkLaw.big.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    simp [test,cost,topRank]
  attained := fun v => ⟨true,by simp [test,cost,topRank]⟩

/-- Exact simultaneous exceptional sets at every real parameter. -/
theorem projection {m k : ℕ} {t : ℝ} (hk : 0 < k) (kt : (k : ℝ) < t) (tm : t ≤ m) :
    ExactSharp m k t :=
  SharpExactExamples.projection clock hk kt tm

theorem dim (v : Circle) : dimH (N v) = 1 := by
  have mass : sigma v (N v) = 1 := by
    rw [← measure_univ (μ:=sigma v)]
    exact measure_congr (eventuallyEq_univ.mpr (SharpLocalClock.carried v).2)
  apply le_antisymm
  · refine (dimH_mono (subset_univ (N v))).trans_eq ?_
    rw [Real.dimH_of_nonempty_interior (by simp)]
    simp
  simpa using mass_lower _ (GPAllDirections.line v) (s:=N v) (by rw [mass]; exact one_ne_zero)

/-- The null directions produced by the lattice recurrence form a dense
Gδ. We make no assertion that this is the full singular locus. -/
def dark : Set Circle := recurrent tiny.unit tiny.N

theorem residual : Dense dark ∧ IsGδ dark :=
  ⟨recurrent_dense (recurrent_rotation tiny_residue tiny.base_as_product) tiny.pos,
    recurrent_Gdelta _ _⟩

theorem zero {v : Circle} (h : v ∈ dark) : volume (N v) = 0 :=
  tiny.null_projection tiny.base_as_product
    ⟨-117,44,by norm_num [tiny],by norm_num [tiny]⟩
    (grid_lattice 6) (by norm_num [tiny]) h

theorem direction {v : Circle} (h : v ∈ dark) : OneDirection v :=
  ⟨zero h,(GPAllDirections.line v).mono fun _ he _ hb => he.eventually_const_lt hb⟩

theorem singular {v : Circle} (h : v ∈ dark) : sigma v ⟂ₘ volume := by
  apply Measure.MutuallySingular.symm
  exact Measure.MutuallySingular.mk (zero h) (ae_iff.mp (SharpLocalClock.carried v).2)
    (by intro x _; exact em (x ∈ N v))

end ConditionalPowers.GPSharpness
