import ConditionalPowers.GPMultiplicity
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.Function

/-! A bounded subinvariant intensity for this irrational rotation is
constant on all forward tails at almost every angle. -/

noncomputable section
set_option maxHeartbeats 65000
namespace SliceOscillations.Rotation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open Real

local instance period_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

abbrev Torus := AddCircle (2 * π)
def e : Torus ≃ₜ Circle := AddCircle.homeomorphCircle (by positivity : 2*π ≠ 0)
def shift : Torus := e.symm (tiny.unit⁻¹)

theorem step (x : Torus) (n : ℕ) : e (x + n • shift) = e x * spin n := by
  have eq : e (x + n • shift) = e x * (e shift)^n := by
    simp only [e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add,AddCircle.toCircle_nsmul]
  rw [eq,shift,e.apply_symm_apply]
  rfl

theorem ergodic : Ergodic (fun x : Torus => x + shift) volume := by
  apply AddCircle.ergodic_add_right.mpr
  by_contra ne
  let k := addOrderOf shift
  have hp : 0 < k := Nat.pos_of_ne_zero ne
  have h := step 0 k
  rw [show k • shift = 0 from addOrderOf_nsmul_eq_zero shift,add_zero] at h
  have eq : spin k = 1 := mul_left_cancel (h.symm.trans (mul_one (e 0)).symm)
  rw [spin,inv_pow,inv_eq_one] at eq
  apply (tiny_residue.pow k hp).not_real
  rw [tiny.base_as_product,mul_pow,← Circle.coe_pow,eq,Circle.coe_one,
    mul_one,← Complex.ofReal_pow]
  exact Complex.ofReal_im _

theorem lift (p : Torus → Prop) (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ θ : ℝ, p (θ : Torus) := by
  let I := fun n : ℤ => Ioc ((n : ℝ)-1) ((n : ℝ)-1+2*π)
  have cover : ⋃ n, I n = univ := by
    apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨⌈x⌉,?_,?_⟩
    · linarith [Int.ceil_lt_add_one x]
    linarith [Int.le_ceil x,Real.two_le_pi]
  have main : ∀ᵐ θ : ℝ ∂(volume.restrict (⋃ n, I n)), p (θ : Torus) := by
    refine (ae_restrict_iUnion_iff _ _).mpr fun n => ?_
    exact (AddCircle.measurePreserving_mk (2*π) ((n:ℝ)-1)).quasiMeasurePreserving.ae h
  rw [cover,Measure.restrict_univ] at main
  exact main

theorem subinvariant {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (er : Ergodic T μ) {g : X → ℝ≥0∞} (mg : Measurable g)
    (cap : ∀ x, g x ≤ 50) (up : ∀ x, g x ≤ g (T x)) :
    ∃ c, ∀ᵐ x ∂μ, g x = c := by
  have mp := er.toMeasurePreserving
  have bound : (∫⁻ x, g x ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (f := g) (g := fun _ => 50) cap)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have inc : g ≤ᵐ[μ] g ∘ T := ae_of_all _ up
  have eq : g =ᵐ[μ] g ∘ T :=
    ae_eq_of_ae_le_of_lintegral_le inc bound (mg.comp mp.measurable).aemeasurable
      (mp.lintegral_comp mg).le
  exact er.ae_eq_const_of_ae_eq_comp₀ mg.nullMeasurable eq.symm

theorem forward {g : Torus → ℝ≥0∞} {c : ℝ≥0∞} (hc : ∀ᵐ x ∂volume, g x = c) :
    ∀ᵐ x : Torus, ∀ n : ℕ, g (x + n • shift) = c := by
  refine ae_all_iff.mpr fun n => ?_
  have mp : MeasurePreserving (fun x => x + n • shift) volume volume :=
    measurePreserving_add_right volume (n • shift)
  exact mp.quasiMeasurePreserving.ae (p := fun x => g x = c) hc

theorem constant (f : Circle → ℝ≥0∞) (mf : Measurable (fun x : Torus => f (e x))) (cap : ∀ v, f v ≤ 50)
    (up : ∀ v, f v ≤ f (v * spin 1)) :
    ∃ c : ℝ≥0∞, ∀ᵐ θ : ℝ, f (Circle.exp θ) = c ∧
      ∀ n, f (Circle.exp θ * spin n) = c := by
  let g := f ∘ e
  let T := fun x : Torus => x + shift
  have mg : Measurable g := mf
  have inc (x : Torus) : g x ≤ g (T x) := by
    have h := step x 1
    rw [one_smul] at h
    exact (up (e x)).trans_eq (congrArg f h.symm)
  obtain ⟨c,hc⟩ := subinvariant (g := g) ergodic mg (fun x => cap (e x)) inc
  have tails := forward (g := g) hc
  have angular (θ : ℝ) : e (θ : Torus) = Circle.exp θ := by
    unfold e
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
      div_self (by positivity : 2*π ≠ 0),one_mul]
  refine ⟨c,?_⟩
  filter_upwards [lift (fun x => g x = c) hc,lift (fun x => ∀ n : ℕ, g (x + n • shift) = c) tails] with θ h hs
  rw [← angular]
  refine ⟨h,fun n => ?_⟩
  exact (congrArg f (step (θ : Torus) n).symm).trans (hs n)

end SliceOscillations.Rotation
