import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic
import MultiplicativeConvolutions.Renewal

/-! Measure-preserving changes of initial clock state transport the
clock density by the inverse translation. The finite stationary
identity is reduced to a pointwise incoming-density equality. -/
noncomputable section
namespace ConditionalPowers.ClockDensityTransport
open MeasureTheory Set Finset
open scoped ENNReal

variable {S I : Type*} [MeasurableSpace S] [Fintype I]

omit [Fintype I] in
theorem transport_density (m : Measure S) (T : S≃ᵐ S)
    (hT : MeasurePreserving T m m) (ρ : S→ℝ≥0∞) (hρ : Measurable ρ) :
    Measure.map T (m.withDensity ρ)=m.withDensity (ρ∘T.symm) := by
  ext V hV
  rw [Measure.map_apply T.measurable hV,withDensity_apply _ (T.measurable hV),withDensity_apply _ hV]
  have H := setLIntegral_map (μ:=m) hV (hρ.comp T.symm.measurable) T.measurable
  rw [hT.map_eq] at H
  simpa only [Function.comp_apply,MeasurableEquiv.symm_apply_apply] using H.symm

theorem sum_transported_branches
    (m : Measure S) (T : I→S≃ᵐ S) (hT : ∀ i,MeasurePreserving (T i) m m)
    (q : I→ℝ≥0∞) (ρ : I→S→ℝ≥0∞) (hρ : ∀ i,Measurable (ρ i)) :
    (∑ i,q i • Measure.map (T i) (m.withDensity (ρ i)))=
      m.withDensity (fun x=>∑ i,q i*ρ i ((T i).symm x)) := by
  classical
  ext V hV
  rw [Measure.finset_sum_apply,withDensity_apply _ hV]
  have hφ (i : I) : Measurable (fun x=>q i*ρ i ((T i).symm x)) :=
    measurable_const.mul ((hρ i).comp (T i).symm.measurable)
  rw [lintegral_finset_sum Finset.univ (fun i _=>hφ i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply,smul_eq_mul,transport_density m (T i) (hT i) (ρ i) (hρ i),
    withDensity_apply _ hV]
  exact (lintegral_const_mul _ ((hρ i).comp (T i).symm.measurable)).symm

theorem clock_density_stationary
    (m : Measure S) (T : I→S≃ᵐ S) (hT : ∀ i,MeasurePreserving (T i) m m)
    (q : I→ℝ≥0∞) (ρ : I→S→ℝ≥0∞) (hρ : ∀ i,Measurable (ρ i))
    (ρ₀ : S→ℝ≥0∞) (h : ∀ x,(∑ i,q i*ρ i ((T i).symm x))=ρ₀ x) :
    (∑ i,q i • Measure.map (T i) (m.withDensity (ρ i)))=m.withDensity ρ₀ := by
  rw [sum_transported_branches m T hT q ρ hρ,funext h]

/-- The exact old one-arm reverse-renewal identity combines for
arbitrarily many simultaneous clocks, without a common lattice. -/
theorem product_incoming_balance {A : I→Type*} [∀ i,Fintype (A i)]
    (p d : ∀ i,A i→ℝ) (hp : ∀ i,∑ a,p i a=1)
    (lo : I→ℝ) (hd : ∀ i a,lo i≤d i a)
    (n : I→ℕ) (u t : I→ℝ) (ht : ∀ i,0≤t i)
    (hn : ∀ i,t i<(n i+1:ℝ)*lo i) :
    (∏ i,MultiplicativeConvolutions.incoming (p i) (d i) (n i) (u i) (t i)) =
      ∏ i,MultiplicativeConvolutions.survive (p i) (d i) (u i) := by
  exact Finset.prod_congr rfl (fun i _=>
    MultiplicativeConvolutions.renewal_balance (p i) (d i) (hp i) (hd i) (n i)
      (u i) (t i) (ht i) (hn i))

#print axioms transport_density
#print axioms sum_transported_branches
#print axioms clock_density_stationary
#print axioms product_incoming_balance
end ConditionalPowers.ClockDensityTransport
