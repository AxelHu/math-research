import CutOverlaps.CrossingTerminal
import CutOverlaps.Gibbs

/-! For an arbitrary past sigma algebra, give a finite observation its
actual conditional Shannon entropy as a random variable. Averaging
over an event of that past costs at most the entropy on the event,
including atoms of zero probability. -/
noncomputable section
open MeasureTheory Set Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells

variable {Ω : Type*} (G : MeasurableSpace Ω) [M : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]


def posterior (U : Set Ω) := μ[U.indicator (fun _ => (1:ℝ)) | G]
def term (U : Set Ω) (x : Ω) := posterior G μ U x * bits (posterior G μ U x)

theorem tangent {a q : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) (p : 0 < q) :
    a * bits a ≤ a * bits q + (q-a)/Real.log 2 := by
  simpa only [show bits 1 = 0 by simp [bits],sub_zero,one_mul] using
    (gibbs_atom lo hi p.le fun _ => p)

variable {G} (sub : G ≤ M) {U : Set Ω} (mU : MeasurableSet U)
include sub mU

theorem within :
    ∀ᵐ x ∂μ, 0 ≤ posterior G μ U x ∧ posterior G μ U x ≤ 1 := by
  let f := U.indicator (fun _ => (1:ℝ))
  have lo : 0 ≤ᵐ[μ] f := ae_of_all _ fun x => by simp [f,Set.indicator]; split <;> norm_num
  have hi : f ≤ᵐ[μ] fun _ => (1:ℝ) := ae_of_all _ fun x => by simp [f,Set.indicator]; split <;> norm_num
  have h := condExp_mono (m := G) ((integrable_const (1:ℝ)).indicator mU) (integrable_const 1) hi
  rw [condExp_const sub] at h
  filter_upwards [condExp_nonneg (m := G) lo,h] with x hx hy
  exact ⟨hx,hy⟩

theorem term_integrable : Integrable (term G μ U) μ := by
  have it : Integrable (posterior G μ U) μ := integrable_condExp
  have meas := it.aestronglyMeasurable.aemeasurable
  apply Integrable.of_bound
    (meas.mul (meas.log.neg.div_const (Real.log 2))).aestronglyMeasurable (1/Real.log 2)
  filter_upwards [within μ sub mU] with x hx
  change ‖posterior G μ U x * bits (posterior G μ U x)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hx.1 (bits_nonneg hx.1 hx.2))]
  refine (tangent hx.1 hx.2 zero_lt_one).trans ?_
  rw [show bits 1 = 0 by simp [bits],mul_zero,zero_add]
  exact div_le_div_of_nonneg_right (sub_le_self _ hx.1) log_two_pos.le

theorem term_bill {C : Set Ω} (known : MeasurableSet[G] C) :
    (∫ x in C, term G μ U x ∂μ) ≤
      μ.real (C ∩ U) * (bits (μ.real (C ∩ U)) - bits (μ.real C)) := by
  let f := posterior G μ U
  have it : Integrable f (μ.restrict C) := integrable_condExp.integrableOn
  have mass : (∫ x in C, f x ∂μ) = μ.real (C ∩ U) := by
    unfold f posterior
    rw [setIntegral_condExp sub ((integrable_const (1:ℝ)).indicator mU) known,
      setIntegral_indicator mU,setIntegral_const,smul_eq_mul,mul_one]
  have b := ae_restrict_of_ae (s := C) (within μ sub mU)
  by_cases live : 0 < μ.real (C ∩ U)
  · have cc := live.trans_le (measureReal_mono Set.inter_subset_left)
    let q := μ.real (C ∩ U)/μ.real C
    have pp : 0 < q := div_pos live cc
    have t := integral_mono_ae (term_integrable μ sub mU).integrableOn
      ((it.mul_const (bits q)).add (((integrable_const q).sub it).div_const (Real.log 2)))
      (show term G μ U ≤ᵐ[μ.restrict C] (fun x => f x*bits q + (q-f x)/Real.log 2) by
        filter_upwards [b] with x hx
        exact tangent hx.1 hx.2 pp)
    change (∫ x in C, term G μ U x ∂μ) ≤ ∫ x in C, f x*bits q + (q-f x)/Real.log 2 ∂μ at t
    have dif : Integrable (fun x => q - f x) (μ.restrict C) := (integrable_const q).sub it
    rw [integral_add (it.mul_const _) (dif.div_const _),
      integral_mul_const,integral_div,integral_sub (integrable_const _) it,mass,
      setIntegral_const,smul_eq_mul,show μ.real C * q = μ.real (C ∩ U) from
        mul_div_cancel₀ _ cc.ne',sub_self,zero_div,add_zero] at t
    have e : bits q = bits (μ.real (C ∩ U)) - bits (μ.real C) := by
      unfold q bits
      rw [Real.log_div live.ne' cc.ne']
      ring
    rwa [e] at t
  have z := le_antisymm (not_lt.mp live) (measureReal_nonneg (μ := μ) (s := C ∩ U))
  have nn : 0 ≤ᵐ[μ.restrict C] f := b.mono fun _ h => h.1
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn it).mp (mass.trans z)
  have zz : (∫ x in C, term G μ U x ∂μ) = ∫ _ in C, (0:ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    change f x * bits (f x) = 0
    rw [show f x = 0 from hx,zero_mul]
  rw [zz,integral_zero,z,zero_mul]

end CutOverlaps.Dictionary.Past
