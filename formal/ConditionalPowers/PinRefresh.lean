import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! The pins can have different laws. A fresh draw in one coordinate
leaves the product unchanged. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory Set Function
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {T : I → Type*}
    [∀ i, MeasurableSpace (T i)]
    (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)]

def refresh (i : I) (z : (∀ i,T i) × T i) : ∀ i,T i := update z.1 i z.2

omit [Fintype I] in
theorem refresh_measurable (i : I) : Measurable (refresh (T:=T) i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j
    simpa only [refresh,update_self] using (measurable_snd : Measurable (Prod.snd (α:=∀ i,T i) (β:=T i)))
  · simpa only [refresh,update_of_ne h] using
      (measurable_pi_apply j (X:=T)).comp (measurable_fst (β:=T i))

theorem refresh_law (i : I) :
    Measure.pi ν = ((Measure.pi ν).prod (ν i)).map (refresh i) := by
  refine Measure.pi_eq ?_
  intro s hs
  have e : refresh i ⁻¹' (univ.pi s) = univ.pi (update s i univ) ×ˢ s i := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod,refresh]
    constructor
    · intro h
      refine ⟨?_,by simpa using h i⟩
      intro j
      by_cases hji : j = i
      · subst j
        simp
      · simpa only [update_of_ne hji] using h j
    · rintro ⟨ha,hb⟩ j
      by_cases hji : j = i
      · subst j
        simpa using hb
      · simpa only [update_of_ne hji] using ha j
  rw [Measure.map_apply (refresh_measurable i) (.univ_pi hs), e, Measure.prod_prod,
    Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => ν j (s j)) (Finset.mem_univ i),
    update_self, measure_univ, one_mul, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

theorem sections (i : I) {S : Set (∀ i,T i)} (hS : MeasurableSet S) {B : ℝ≥0∞}
    (hs : ∀ x : ∀ i,T i, ν i {y | update x i y ∈ S} ≤ B) :
    Measure.pi ν S ≤ B := by
  have hm := refresh_measurable (T:=T) i
  rw [refresh_law ν i, Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  apply (lintegral_mono (g:=fun _ => B) hs).trans
  rw [lintegral_const, measure_univ, mul_one]

#print axioms sections
end ConditionalPowers.PinSlab
