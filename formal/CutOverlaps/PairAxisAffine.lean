import CutOverlaps.PairCurveTransfer
import CutOverlaps.LineSimilarity

/-! Real affine maps restricted to an arbitrary complex domain
which meets the reference segment at its midpoint. We do not
need the domain to contain the rest of the segment. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve
open Components

structure AxisModel {A : Type*} (U : Set ℂ) (f : A → ℂ → ℂ) where
  family : OpenFamily U f
  a : A → ℝ
  b : A → ℝ
  size : ∀ i, 0 < |a i| ∧ |a i| < 1
  midpoint : ((1/2:ℝ):ℂ) ∈ U
  rule : ∀ i, ∀ z ∈ U, f i z = (a i:ℂ)*z+(b i:ℂ)
  inv : ∀ i, MapsTo (fun x => a i*x+b i) Line.segment Line.segment

namespace AxisModel

variable {A : Type*} {U : Set ℂ} {f : A → ℂ → ℂ} (m : AxisModel U f)

def line (i : A) (x : ℝ) := m.a i*x+m.b i

theorem slope (i : A) (x : ℝ) : deriv (m.line i) x = m.a i := by
  exact (((hasDerivAt_id' x).const_mul (m.a i)).add_const (m.b i)).deriv.trans (mul_one _)

theorem complex_slope (i : A) {z : ℂ} (hz : z ∈ U) :
    deriv (f i) z = (m.a i:ℂ) := by
  have localEq : f i =ᶠ[𝓝 z] fun x => (m.a i:ℂ)*x+(m.b i:ℂ) :=
    (m.family.op.eventually_mem hz).mono (m.rule i)
  rw [localEq.deriv_eq,(((hasDerivAt_id' z).const_mul (m.a i:ℂ)).add_const (m.b i:ℂ)).deriv,
    mul_one]

theorem interval : Line.Interval m.line := by
  refine ⟨m.inv,fun i _ _ => (analyticAt_const.mul analyticAt_id).add analyticAt_const,?_⟩
  intro i x _
  rw [m.slope]
  exact m.size i

theorem affine (n : ℕ) (w : Path A) :
    ∃ a b : ℝ, (∀ z ∈ U, composeMaps f n w z = (a:ℂ)*z+(b:ℂ)) ∧
      ∀ x : ℝ, composeMaps m.line n w x = a*x+b := by
  induction n with
  | zero => exact ⟨1,0,by simp [composeMaps],by simp [composeMaps]⟩
  | succ n ih =>
    obtain ⟨a,b,outer,real⟩ := ih
    refine ⟨a*m.a (w n),a*m.b (w n)+b,?_,?_⟩
    · intro z hz
      rw [composeMaps,Function.comp_apply,outer _ ((m.family.letter _).maps hz),m.rule _ z hz,
        Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
      ring
    intro x
    rw [composeMaps,Function.comp_apply,real,line]
    ring

theorem identity (n : ℕ) (w : Path A) {x : ℝ} (hx : (x:ℂ) ∈ U) :
    composeMaps f n w x = ((composeMaps m.line n w x:ℝ):ℂ) := by
  obtain ⟨a,b,outer,real⟩ := m.affine n w
  rw [outer _ hx,real,Complex.ofReal_add,Complex.ofReal_mul]

end AxisModel
end CutOverlaps.Curve