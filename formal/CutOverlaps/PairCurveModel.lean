import CutOverlaps.PairOpenStatement

/-! A bounded coordinate domain and an invariant relatively closed
open part of the real axis. The real part need not be connected.
One distinguished generator is linear in this coordinate. -/

noncomputable section
open Set Filter Topology Function RealMultipliers
namespace CutOverlaps.Curve

variable {A : Type*} {Ω : Set ℂ} {f : A → ℂ → ℂ}

def Straight (Ω : Set ℂ) (f : A → ℂ → ℂ) : Prop :=
  ∀ i, ∃ a b : ℂ, ∀ z ∈ Ω, f i z = a*z+b

structure Model (Ω : Set ℂ) (f : A → ℂ → ℂ) where
  family : OpenFamily Ω f
  bounded : Bornology.IsBounded Ω
  E : Set ℝ
  openE : IsOpen E
  origin : 0 ∈ E
  inside : Complex.ofReal '' E ⊆ Ω
  closed : IsOpen (Ω \ Complex.ofReal '' E)
  stable : ∀ i, MapsTo (f i) (Complex.ofReal '' E) (Complex.ofReal '' E)
  ref : A
  ratio : ℝ
  size : 0 < |ratio| ∧ |ratio| < 1
  linear : ∀ z ∈ Ω, f ref z = (ratio:ℂ)*z
  bent : ¬ Straight Ω f

namespace Model

variable (m : Model Ω f)

def locus := Complex.ofReal '' m.E

theorem zero : 0 ∈ m.locus := ⟨0,m.origin,Complex.ofReal_zero⟩

include m in
theorem center : 0 ∈ Ω := m.inside m.zero

theorem fixes : f m.ref 0 = 0 := by rw [m.linear _ m.center,mul_zero]

theorem real (z : ℂ) (hz : z ∈ m.locus) : z.im = 0 := by
  obtain ⟨x,_,rfl⟩ := hz
  exact Complex.ofReal_im x

theorem at_real (a : A) (x : ℝ) (hx : x ∈ m.E) : (f a x).im = 0 :=
  m.real _ (m.stable a (mem_image_of_mem _ hx))

theorem derivative_real {g : ℂ → ℂ} (an : AnalyticOnNhd ℂ g Ω)
    (real : ∀ x ∈ m.E, (g x).im = 0) (x : ℝ) (hx : x ∈ m.E) :
    (deriv g x).im = 0 := by
  have hd := (an _ (m.inside (mem_image_of_mem _ hx))).differentiableAt.hasDerivAt
  have heq : (fun y : ℝ => g y) =ᶠ[𝓝 x] fun y : ℝ => ((g y).re : ℂ) := by
    filter_upwards [m.openE.eventually_mem hx] with y hy
    exact (ofReal_re_of_im (real y hy)).symm
  have he := hd.comp_ofReal.unique (hd.real_of_complex.ofReal_comp.congr_of_eventuallyEq heq)
  exact (congrArg Complex.im he).trans (Complex.ofReal_im _)

theorem real_deriv (i : A) (x : ℝ) (hx : x ∈ m.E) :
    (deriv (f i) x).im = 0 :=
  m.derivative_real (m.family.letter i).hol (m.at_real i) x hx

theorem real_second (i : A) (x : ℝ) (hx : x ∈ m.E) :
    (deriv (deriv (f i)) x).im = 0 :=
  m.derivative_real (m.family.letter i).hol.deriv (m.real_deriv i) x hx

theorem powers (n : ℕ) (z : ℂ) (hz : z ∈ Ω) :
    (f m.ref)^[n] z = (m.ratio:ℂ)^n*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',m.linear _ ((m.family.letter m.ref).maps.iterate n hz),
      ih,pow_succ',mul_assoc]

theorem const_deriv (z : ℂ) (hz : z ∈ Ω) : deriv (f m.ref) z = (m.ratio:ℂ) := by
  have eq : f m.ref =ᶠ[𝓝 z] fun t => (m.ratio:ℂ) * t :=
    (m.family.op.eventually_mem hz).mono m.linear
  exact eq.deriv_eq.trans (((hasDerivAt_id' z).const_mul (m.ratio:ℂ)).deriv.trans (mul_one _))

end Model
end CutOverlaps.Curve
