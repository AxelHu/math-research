import MultiplicativeConvolutions.FiniteReportEntropy
import MultiplicativeConvolutions.CalendarInformationBounds

/-! The finite-input entropy formula is measurable even with unbounded
integer report labels, and has a bound independent of the report. -/
noncomputable section
namespace MultiplicativeConvolutions.ReportRegularity
open Set MeasureTheory
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyCapacity
open scoped Classical BigOperators

variable {W A Ω : Type*} [Fintype W]
theorem measurable_H [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableEq A]
    (p : Ω→W→ℝ) (f : Ω→W→A) (hp : ∀ w,Measurable (fun z=>p z w))
    (hf : ∀ w,Measurable (fun z=>f z w)) : Measurable (fun z=>H (p z) (f z)) := by
  apply Finset.measurable_sum
  intro w _
  apply (hp w).mul
  apply Measurable.neg
  apply Real.measurable_log.comp
  simp_rw [mass,Finset.sum_filter]
  apply Finset.measurable_sum
  intro u _
  exact Measurable.ite (measurableSet_eq_fun (hf u) (hf w)) (hp u) measurable_const

theorem report_band [Nonempty W] (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1) (f : W→A) :
    0≤H p f ∧ H p f≤Real.log (Fintype.card W) := by
  let F := restricted f
  have hm (a : Support f) : 0≤mass p F a := Finset.sum_nonneg fun w _=>hp w
  have hT : ∑ a,mass p F a=1 := (mass_sum p F).trans h1
  rw [←H_restrict p f,H_finite]
  change 0≤entropy (mass p F) ∧ entropy (mass p F)≤_
  refine ⟨Finset.sum_nonneg (fun a _=>?_),(entropy_le_log_supported _ hm hT Finset.univ
    (fun a ha=>False.elim (ha (Finset.mem_univ a)))).trans ?_⟩
  · have hM := (Finset.single_le_sum (fun a _=>hm a) (Finset.mem_univ a)).trans_eq hT
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hm a)) (Real.log_nonpos (hm a) hM)
  · have hpos : 0<Fintype.card (Support f) := by
      apply Fintype.card_pos_iff.mpr
      exact Nonempty.map F inferInstance
    have hc : Fintype.card (Support f)≤Fintype.card W := by
      simpa only [Support,Fintype.card_coe,Finset.card_univ] using
        (Finset.card_image_le (s:=(Finset.univ : Finset W)) (f:=f))
    rw [Finset.card_univ]
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hc)

end MultiplicativeConvolutions.ReportRegularity
