import MultiplicativeConvolutions.CalendarConditionalExpectation
import MultiplicativeConvolutions.ActualRenewalState

/-! A revealed calendar containing the signed slopes determines the
actual renewal cuts and signed states. Together with the simultaneous
finite-word posterior this justifies making block-dependent cuts
after conditioning without revealing extra original letters. -/
noncomputable section
namespace MultiplicativeConvolutions.RevealedClockDeterminesStop
open Set Filter MeasureTheory
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CalendarPrefixConditioning
open MultiplicativeConvolutions.CalendarConditionalExpectation
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.ActualCalendarPosterior

variable {A B : Type*}

theorem elapsed_eq_of_letterwise (d : A→ℝ) (e : B→ℝ) (x : ℕ→A) (y : ℕ→B)
    (h : ∀ j,d (x j)=e (y j)) (N : ℕ) : elapsed d x N=elapsed e y N :=
  Finset.sum_congr rfl (fun j _=>h j)

theorem firstCut_eq_of_letterwise (d : A→ℝ) (e : B→ℝ) (x : ℕ→A) (y : ℕ→B)
    {a : ℝ} (ha : 0<a) (hD : ∀ j,a≤d j) (hE : ∀ j,a≤e j)
    (h : ∀ j,d (x j)=e (y j)) (t : ℝ) :
    firstCut d ha hD x t=firstCut e ha hE y t := by
  have HE := elapsed_eq_of_letterwise d e x y h
  apply le_antisymm
  · apply Nat.find_min' (exists_cut d ha hD x t)
    rw [HE]
    exact firstCut_reaches e ha hE y t
  · apply Nat.find_min' (exists_cut e ha hE y t)
    rw [←HE]
    exact firstCut_reaches d ha hD x t

variable {m : ℕ} {L : Type*} [MeasurableSpace L]

omit [MeasurableSpace L] in
theorem revealedCalendar_determines_cut (d : Fin m→ℝ) (g : Fin m→L) (e : L→ℝ)
    (hde : ∀ j,d j=e (g j)) (x : ℕ→Fin m) {a : ℝ} (ha : 0<a)
    (hD : ∀ j,a≤d j) (hE : ∀ l,a≤e l) (t : ℝ) :
    firstCut d ha hD x t=firstCut e ha hE (calendar g x) t :=
  firstCut_eq_of_letterwise d e x (calendar g x) ha hD hE (fun j=>hde (x j)) t

theorem measurable_calendar_elapsed {d : L→ℝ} (hd : Measurable d) (N : ℕ) :
    Measurable (fun x=>elapsed d x N) := by
  induction N with
  | zero => simp [elapsed]
  | succ N ih =>
    simp only [elapsed_succ]
    exact ih.add (hd.comp (measurable_pi_apply N))

theorem revealed_cut_calendar_measurable (d : Fin m→ℝ) (g : Fin m→L) {e : L→ℝ}
    (he : Measurable e) (hde : ∀ j,d j=e (g j)) {a : ℝ} (ha : 0<a)
    (hD : ∀ j,a≤d j) (hE : ∀ l,a≤e l) (t : ℝ) :
    Measurable[calendarSigma g] (fun x=>firstCut d ha hD x t) := by
  have H : (fun x=>firstCut d ha hD x t)=
      (fun x=>firstCut e ha hE x t) ∘ calendar g :=
    funext fun x=>revealedCalendar_determines_cut d g e hde x ha hD hE t
  rw [H]
  have hcut : Measurable (fun x=>firstCut e ha hE x t) :=
    measurable_find (fun x=>exists_cut e ha hE x t)
      (fun k=>measurableSet_le measurable_const (measurable_calendar_elapsed he k))
  exact hcut.comp (Measurable.of_comap_le le_rfl)

theorem actual_calendar_posterior_simultaneous [MeasurableSingletonClass L]
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (g : Fin m→L) :
    ∀ᵐ x ∂law μ,∀ k : ℕ,∀ w : Fin k→Fin m,
      ((law μ)[(cell w).indicator (fun _=>(1:ℝ)) | calendarSigma g]) x =
        (prefixEvent g (fun i=>g (w i))).indicator
          (fun _=>(∏ i,μ {w i}/letterLabelMass μ g (w i)).toReal) x := by
  exact ae_all_iff.mpr (fun k=>ae_all_iff.mpr (fun (w : Fin k→Fin m)=>actual_calendar_condExp_word μ g w))

end MultiplicativeConvolutions.RevealedClockDeterminesStop
