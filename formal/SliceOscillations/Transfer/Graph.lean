import SliceOscillations.Transfer.Compact

/-! The incidence graph of the projected Gaussian set is compact. Its
transport sums count all hits, with separate terms for different words
at the very same scalar observation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Graph

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Sections Words Hopf

def graph : Set Space := {z | z.2 ∈ N (e z.1)}

theorem compact : IsCompact graph := by
  let F : Torus × ℂ → Space := fun x => (x.1,project (e x.1) x.2)
  have c : Continuous F := continuous_fst.prodMk (Complex.continuous_re.comp
    ((continuous_subtype_val.comp (e.continuous.comp continuous_fst)).mul continuous_snd))
  have eq : graph = F '' (univ ×ˢ tiny.attractor) := by
    ext ⟨a,y⟩
    constructor
    · rintro ⟨z,hz,e⟩
      exact ⟨(a,z),⟨mem_univ _,hz⟩,Prod.ext rfl e⟩
    rintro ⟨⟨b,z⟩,⟨_,hz⟩,h⟩
    rw [← h]
    exact ⟨z,hz,rfl⟩
  rw [eq]
  exact (isCompact_univ.prod tiny.compact).image c

theorem section_length (x : Torus) (n : ℕ) :
    width graph (turn x n) = volume.real (N (e x * spin n)) := by
  rw [← Rotation.step]
  rfl

theorem membership (z : Space) {n : ℕ} (w : Word n) :
    w ∈ hit (e z.1) z.2 univ n ↔ takeWord w z ∈ graph := by
  rw [hit_iff,Y_eq]
  change z.2 ∈ branch (e z.1) w '' N (e z.1 * spin n) ↔
    Branches.inverse (e z.1) w z.2 ∈ N (e (z.1 + n • Rotation.shift))
  rw [Rotation.step]
  constructor
  · rintro ⟨t,h,e⟩
    rw [← e,Branches.left]
    exact h
  intro h
  refine ⟨_,h,?_⟩
  rw [branch,Branches.inverse,radius,inv_mul_cancel_left₀ (scale_pos n).ne',add_sub_cancel]

def B (v : Circle) (y : ℝ) (n : ℕ) :=
  (125/169:ℝ)^n * GPBranchCount.count v y univ n

theorem hits (z : Space) (n : ℕ) : S n (ind graph) z = B (e z.1) z.2 n :=
  Tests.count _ _ _ (membership z)

def error (v : Circle) (y : ℝ) (n : ℕ) :=
  |B v y n - Averages.Offsets.density v y * volume.real (N (v * spin n))|

theorem average (x : Torus) (y : ℝ) :
    Closure.discrepancy (Compact.score graph) (x,y) = Averages.Maximal.avg (error (e x) y) := by
  unfold Closure.discrepancy
  congr 1
  funext n
  rw [Compact.score,hits,section_length,error,mul_comm (volume.real (N _))]

end SliceOscillations.Transfer.Graph
