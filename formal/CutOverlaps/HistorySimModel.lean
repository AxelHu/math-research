import CutOverlaps.HistorySimSource
import CutOverlaps.PairCurveTransfer
import CutOverlaps.PairOpenReal

/-! A normalized affine model of a holomorphic family. Both entropy
and exponent refer to the original family after transport. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
open RealMultipliers
variable {A : Type*} {Ω : Set ℂ} {φ : A → ℂ → ℂ}

structure Model (Ω : Set ℂ) (φ : A → ℂ → ℂ) where
  q : Frame A
  U : Set ℂ
  h : ℂ → ℂ
  k : ℂ → ℂ
  chart : Chart Ω U h k
  family : OpenFamily U q.map
  eq : ∀ i, ∀ z ∈ Ω, q.map i (h z) = h (φ i z)

namespace Model
variable (m : Model Ω φ)

theorem homothetic (real : m.q.real) : ConjugateHomothetic Ω (range φ) := by
  refine ⟨m.h,m.chart.hol,m.chart.left.injOn,?_⟩
  rintro _ ⟨i,rfl⟩
  have cast : ((m.q.a i).re : ℂ) = m.q.a i := by
    apply Complex.ext
    · rfl
    exact (real i).symm
  have nz : (m.q.a i).re ≠ 0 := by
    intro e
    exact (norm_pos_iff.mp (m.q.size i).1) (by rw [←cast,e,Complex.ofReal_zero])
  refine ⟨_,nz,m.q.b i,?_⟩
  intro z hz
  rw [cast,←m.eq _ _ hz]
  rfl

theorem real_iff (F : OpenFamily Ω φ) : m.q.real ↔ AllReal Ω φ := by
  refine ⟨fun h => F.real_iff.mpr (Or.inr (m.homothetic h)),?_⟩
  intro yes i
  obtain ⟨p,hp,fix⟩ := (F.fixed_point [i] (List.cons_ne_nil _ _)).1.exists
  change φ i p = p at fix
  have e := m.chart.transport_deriv (F.letter i).hol (F.letter i).maps (m.eq i) hp
  rw [m.q.derivative,fix,mul_comm (deriv m.h p)] at e
  rw [mul_right_cancel₀ (m.chart.nonzero hp) e]
  exact yes [i] (List.cons_ne_nil _ _) p hp fix

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem source (F : OpenFamily Ω φ) (p : Process A)
    {D : ℝ} (dim : Ball.Exact (m.q.image p) D) (nn : 0 ≤ D)
    (le : D * Natural.chi p m.q.marker ≤ rateOf m.q.letter p) :
    SourceConclusion Ω φ p D :=
  Curve.transfer F m.family m.chart m.eq p nn (m.q.source m.family p dim nn le)

end Model
end CutOverlaps.History.Sim
