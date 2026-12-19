import MultiplicativeConvolutions.CalendarCenterFinitePrefix

/-! Within a supported stopped word, conditional weights do not
decrease compared with the individual prior atoms. -/
noncomputable section
namespace MultiplicativeConvolutions.PrefixPosteriorPositive

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.CalendarCenterFinitePrefix
open scoped Classical ENNReal BigOperators

variable {A V₀ : Type*} [MeasurableSpace A] [MeasurableSpace V₀]
  [Fintype A] [Fintype V₀] [MeasurableSingletonClass A] [MeasurableSingletonClass V₀]

theorem atomKernel_ge_prior (Q : Measure A) [IsProbabilityMeasure Q] (g : A→V₀) (a : A) :
    Q {a}≤atomKernel Q g (g a) {a} := by
  have h := atom_joint_mass Q g a (g a)
  have hEq : (fun z=>(g z,z)) ⁻¹' {(g a,a)}={a} := by ext z; simp +contextual
  have hg : Measurable (fun z : A=>(g z,z)) := measurable_of_countable _
  rw [Measure.map_apply hg (measurableSet_singleton _),hEq] at h
  rw [←h]
  apply mul_le_of_le_one_left'
  rw [Measure.map_apply (measurable_of_countable g) (measurableSet_singleton _)]
  exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ:=Q))

variable {I : Type*} {m : I→ℕ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

theorem prefixPosterior_atom [Fintype I] (k : I→ℕ) (cal : Flat V) (w : Prefix k (fun i=>Fin (m i))) :
    prefixPosterior μ g k cal {w}=∏ p : Σ i,Fin (k i),atomKernel (μ p.1) (g p.1) (cal (p.1,p.2.val)) {w p} := by
  unfold prefixPosterior
  rw [Measure.infinitePi_eq_pi,Measure.pi_singleton]

theorem prefixPosterior_ge_word [Fintype I] (k : I→ℕ) (cal : Flat V)
    (w : Prefix k (fun i=>Fin (m i))) (h : ∀ p : Σ i,Fin (k i),g p.1 (w p)=cal (p.1,p.2.val))
    (p₀ : ℝ≥0∞) (hp₀ : ∀ i j,p₀≤μ i {j}) :
    p₀^(∑ i,k i)≤prefixPosterior μ g k cal {w} := by
  have hCard : Fintype.card (Σ i,Fin (k i))=∑ i,k i := by simp [Fintype.card_sigma]
  rw [prefixPosterior_atom μ g k cal w,←hCard,←Finset.card_univ,←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p _
  rw [←h p]
  exact (hp₀ p.1 (w p)).trans (atomKernel_ge_prior (μ p.1) (g p.1) _)

end MultiplicativeConvolutions.PrefixPosteriorPositive
