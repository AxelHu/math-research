import SliceOscillations.Extrema.SumTest

/-! Adding a multiple of the coordinate sum to a Lipschitz majorant
produces a continuous increasing test. A single Lipschitz constant
controls both signs of the original test on a given compact box. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Compensation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows TestBounds

variable {d : ℕ} {M C η : ℝ} {φ : Test d}

def Modulus (M C η : ℝ) (φ : Test d) :=
  ∀ x ∈ box d M, ∀ y ∈ box d M, |φ x - φ y| ≤ η + C * dist x y

theorem exists_bound (M : ℝ) (c : Continuous φ) (p : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ Modulus M C η φ := by
  obtain ⟨B,h⟩ := CompactTests.estimate (compact d M) c p
  exact ⟨|B|,abs_nonneg _,fun x a y b => (h x a y b _ le_rfl).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self B) dist_nonneg) _)⟩

theorem negative (h : Modulus M C η φ) : Modulus M C η (-φ) := by
  intro x a y b
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact h x a y b

def term (φ : Test d) (C : ℝ) (x y : Circle × (Fin d → ℝ)) :=
  φ y - C * dist x y

def roof (φ : Test d) (C M : ℝ) (x : Circle × (Fin d → ℝ)) :=
  sSup (term φ C x '' box d M)

def paid (φ : Test d) (C M : ℝ) : Test d :=
  fun x => roof φ C M x + C * SumTest.total x

theorem continuous (C M : ℝ) (c : Continuous φ) : Continuous (paid φ C M) := by
  have h : Continuous (roof φ C M) := by
    apply (compact d M).continuous_sSup (f := term φ C)
    exact (c.comp continuous_snd).sub (continuous_const.mul (continuous_fst.dist continuous_snd))
  exact h.add (continuous_const.mul SumTest.continuous)

theorem le (M C : ℝ) {y : Circle × (Fin d → ℝ)}
    (c : Continuous φ) (x : Circle × (Fin d → ℝ)) (b : y ∈ box d M) :
    term φ C x y ≤ roof φ C M x := by
  have z : Continuous (term φ C x) := c.sub (continuous_const.mul (continuous_const.dist continuous_id))
  exact le_csSup ((compact d M).bddAbove_image z.continuousOn) (mem_image_of_mem _ b)

theorem sandwich (c : Continuous φ) (h : Modulus M C η φ)
    {x : Circle × (Fin d → ℝ)} (b : x ∈ box d M) :
    φ x + C * SumTest.total x ≤ paid φ C M x ∧
      paid φ C M x ≤ φ x + C * SumTest.total x + η := by
  have u : φ x ≤ roof φ C M x := by
    simpa only [term,dist_self,mul_zero,sub_zero] using le M C c x b
  have t : roof φ C M x ≤ φ x + η := by
    refine csSup_le ((show (box d M).Nonempty from ⟨x,b⟩).image _) ?_
    rintro _ ⟨y,a,rfl⟩
    unfold term
    linarith [(abs_le.mp (h x b y a)).1]
  unfold paid
  constructor <;> linarith

theorem distance (u : Circle) {x y : Fin d → ℝ} (h : ∀ j, x j ≤ y j) :
    dist (u,x) (u,y) ≤ SumTest.total (u,y) - SumTest.total (u,x) := by
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,SumTest.total,SumTest.total,
    ← Finset.sum_sub_distrib]
  have p (j : Fin d) : 0 ≤ y j - x j := sub_nonneg.mpr (h j)
  refine (dist_pi_le_iff (Finset.sum_nonneg fun j _ => p j)).mpr fun j => ?_
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (p j)]
  exact Finset.single_le_sum (f := fun j => y j-x j) (fun i _ => p i) (Finset.mem_univ j)

theorem increasing (c : Continuous φ) (p : 0 ≤ C) (q : 0 ≤ M) :
    Increasing (paid φ C M) := by
  intro u x y _ h
  have z : (box d M).Nonempty := ⟨(u,0),mem_univ _,fun _ _ => ⟨le_rfl,q⟩⟩
  unfold paid
  apply le_sub_iff_add_le.mp
  refine csSup_le (z.image _) ?_
  rintro _ ⟨w,b,rfl⟩
  have a := le M C c (u,y) b
  have g := mul_le_mul_of_nonneg_left (distance u h) p
  have t := mul_le_mul_of_nonneg_left (dist_triangle (u,y) (u,x) w) p
  rw [dist_comm (u,y) (u,x)] at t
  unfold term at a ⊢
  linarith

end SliceOscillations.Extrema.Compensation
