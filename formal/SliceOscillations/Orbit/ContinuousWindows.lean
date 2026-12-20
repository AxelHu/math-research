import SliceOscillations.Orbit.NetLaw
import SliceOscillations.Orbit.Approximation

/-! Continuous angular observations admit simultaneous windows at
all lags and every starting index, with no constraint on their magnitude. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.ContinuousWindows

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Averages.Maximal Approximation

variable {d : ℕ}

abbrev Test (d : ℕ) := Circle × (Fin d → ℝ) → ℝ

def sample (v : Circle) (a : ℕ → ℝ) (φ : Test d) (l : Fin d → ℕ) (s : ℕ) :=
  avg (fun i => φ (Windows.read l (WindowLaw.directions v) a (i+s)))

def test (g : Torus → ℝ) (φ : Test d) (t : Fin d → Torus) (z : Torus) :=
  φ (e z,fun j => g (z+t j))

def angles (l : Fin d → ℕ) (j : Fin d) := l j • Rotation.shift

def expected (g : Torus → ℝ) (φ : Test d) (l : Fin d → ℕ) :=
  ErgodicMean.mean volume (test g φ (angles l))

theorem identity (x : Torus) (g : Torus → ℝ) (φ : Test d) (l : Fin d → ℕ) (s : ℕ) :
    sample (e x) (observed x g) φ l s =
      avg (fun j : ℕ => test g φ (angles l) (x+s • Rotation.shift+j • Rotation.shift)) := by
  apply congrArg avg
  funext i
  apply congrArg φ
  refine Prod.ext ?_ (funext fun j => ?_)
  · change e x * spin (i+s) = e (x+s • Rotation.shift+i • Rotation.shift)
    rw [← Rotation.step,Nat.add_comm i s,add_smul,add_assoc]
  change g (x+(i+s+l j) • Rotation.shift) =
    g (x+s • Rotation.shift+i • Rotation.shift+ l j • Rotation.shift)
  rw [Nat.add_comm i s,add_smul,add_smul,add_assoc,add_assoc,add_assoc]

theorem uniform (x : Torus) {g : Torus → ℝ} (b : Continuous g) {φ : Test d}
    (c : Continuous φ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l s, |sample (e x) (observed x g) φ l s n - expected g φ l| < ε := by
  let F := fun z : (Torus × (Fin d → Torus)) × Torus => test g φ z.1.2 z.2
  have q : Continuous F := by
    apply c.comp
    exact (e.continuous.comp continuous_snd).prodMk (continuous_pi fun j =>
      b.comp (continuous_snd.add ((continuous_apply j).comp
        (continuous_snd.comp continuous_fst))))
  filter_upwards [NetLaw.torus F q Prod.fst continuous_fst p] with n h l s
  rw [identity]
  exact h (x+s • Rotation.shift,angles l)

end SliceOscillations.Orbit.ContinuousWindows
