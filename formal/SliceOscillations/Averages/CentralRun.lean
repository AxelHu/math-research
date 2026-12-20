import SliceOscillations.Averages.Centred

/-! Conditioning on a fixed run of central digits after time n.
The contribution of each old prefix is exactly the run probability
times the original prefix mass. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.CentralRun

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant Centred

theorem has_centre : ∃ j : Letter, tiny.digit j = 0 := by
  obtain ⟨j,h⟩ := grid_surj (m := 6) (a := 0) (b := 0) (by norm_num) (by norm_num)
  exact ⟨j,by simpa only [Int.cast_zero,Complex.zero_re,Complex.zero_im] using h⟩

def digit : Letter := Classical.choose has_centre

def origin : Stream := fun _ => digit

theorem codes_zero : tiny.code origin = 0 := by
  have a : tiny.code origin = tiny.b⁻¹ * tiny.code origin := by
    nth_rw 1 [tiny.shift origin]
    rw [System.step,show origin 0 = digit from rfl,
      show tiny.digit digit = 0 from Classical.choose_spec has_centre,zero_add]
    rfl
  have b := congrArg (fun z : ℂ => ‖z‖) a
  dsimp only at b
  rw [norm_mul,norm_inv,tiny.hb,show tiny.N = 125 from rfl] at b
  exact norm_eq_zero.mp (by linarith)

def run (k : ℕ) := symbolic (addr k origin)

theorem measurable_run (k : ℕ) : MeasurableSet (run k) := symbolic_meas _

theorem near {k : ℕ} {x : Stream} (hx : x ∈ run k) : ‖tiny.code x‖ ≤ r k := by
  have a := RepresentativeCells.distance (prefix_mem (addr k origin) x hx)
    (prefix_mem (addr k origin) origin (fun _ => rfl))
  rwa [codes_zero,dist_zero_right] at a

def freq (k : ℕ) := p.real (run k)

theorem rate {k : ℕ} (w : Word k) : p.real (symbolic w) = (169:ℝ)⁻¹^k := by
  rw [measureReal_def,Majorant.p,GaussianPins.mass,ENNReal.toReal_pow,ENNReal.toReal_inv]
  norm_num

theorem pos (k : ℕ) : 0 < freq k := by
  rw [freq,run,rate]
  positivity

def centred (k : ℕ) (x : Stream) := (run k).indicator (fun _ => (1:ℝ)) x - freq k

theorem mark (k : ℕ) : Mark (centred k) := by
  have i : Integrable (fun _ : Stream => (1:ℝ)) p := integrable_const _
  refine ⟨(measurable_const.indicator (measurable_run k)).sub measurable_const,?_,?_⟩
  · intro x
    have hlo := pos k
    have hhi : freq k ≤ 1 := by
      simpa using (measureReal_mono (μ := p) (subset_univ (run k)))
    rw [centred,abs_le]
    by_cases h : x ∈ run k
    · rw [Set.indicator_of_mem h]
      constructor <;> linarith
    rw [Set.indicator_of_notMem h]
    constructor <;> linarith
  unfold centred
  rw [integral_sub (i.indicator (measurable_run k)) (integrable_const _),
    integral_indicator (measurable_run k),setIntegral_const,smul_eq_mul,mul_one,
    integral_const,probReal_univ,one_smul,freq,sub_self]

def future (n k : ℕ) := GPProjectedCylinders.drop n ⁻¹' run k

theorem measurable_future (n k : ℕ) : MeasurableSet (future n k) :=
  GPProjectedCylinders.drop_meas n (measurable_run k)

theorem on_region (n k : ℕ) (A : Set Stream) :
    (∫ x in A, Centred.suffix n (centred k) x ∂p) =
      p.real (A ∩ future n k) - p.real A * freq k := by
  have e : Centred.suffix n (centred k) =
      fun x => (future n k).indicator (fun _ => (1:ℝ)) x - freq k := by
    funext x
    by_cases b : x ∈ future n k
    · have hx : GPProjectedCylinders.drop n x ∈ run k := b
      rw [Centred.suffix,centred,Set.indicator_of_mem hx,Set.indicator_of_mem b]
    have hx : GPProjectedCylinders.drop n x ∉ run k := b
    rw [Centred.suffix,centred,Set.indicator_of_notMem hx,Set.indicator_of_notMem b]
  have i : Integrable (fun _ : Stream => (1:ℝ)) (p.restrict A) := integrable_const _
  rw [e,integral_sub (i.indicator (measurable_future n k)) (integrable_const _),
    setIntegral_indicator (measurable_future n k),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one]

theorem conditional (k : ℕ) {n : ℕ} (w : Word n) :
    p.real (symbolic w ∩ future n k) = (169:ℝ)⁻¹^n * freq k := by
  have e := Centred.zero (mark k) w
  rw [on_region,rate,sub_eq_zero] at e
  exact e

end SliceOscillations.Averages.CentralRun
