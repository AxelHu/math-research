import MultiplicativeConvolutions.FinitePosteriorTable
import MultiplicativeConvolutions.FiniteTranslatedGridCost

/-! Raw original prefix entropy is controlled by the conditional
canonical prefix entropy, plus exactly the log cardinalities of the
revealed data and spare bits and a scale-independent grid-list cost. -/
noncomputable section
namespace MultiplicativeConvolutions.PrefixPreservationCost
open MeasureTheory Set Finset
open MultiplicativeConvolutions.FinitePosteriorTable
open MultiplicativeConvolutions.FiniteTranslatedGridCost
open MultiplicativeConvolutions.FiniteMixtureEntropyUpper
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open scoped Classical
variable {J I T : Type*} [Fintype J] [Fintype I] [Fintype T] {A L : J→Type*}
    [∀ i,Fintype (A i)] [∀ i,Fintype (L i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSpace (L i)]
    [∀ i,MeasurableSingletonClass (A i)] [∀ i,MeasurableSingletonClass (L i)]
    (μ : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,A i→L i)

theorem fixed_prefix_cost (X Y : (∀ j,A j)→I→ℝ) (bits : (∀ j,A j)→T)
    (shift : (∀ j,L j)→T→I→ℝ) (r : ℝ) (hr : 0<r)
    (h : ∀ w i,X w i=Y w i+shift (fun j=>g j (w j)) (bits w) i) :
    H (word μ) (fun w=>shiftedIndex r 0 (X w))≤
      (∑ z,prior μ g z*H (row μ g z) (fun w=>shiftedIndex r 0 (Y w)))+
        Real.log (Fintype.card (∀ j,L j))+Real.log (Fintype.card T)+Real.log (5^(Fintype.card I):ℕ) := by
  let L₀ := Real.log (Fintype.card T)+Real.log (5^(Fintype.card I):ℕ)
  have hp z : 0≤prior μ g z := Finset.prod_nonneg fun _ _=>ENNReal.toReal_nonneg
  have hq z w : 0≤row μ g z w := Finset.prod_nonneg fun _ _=>ENNReal.toReal_nonneg
  have hMix := arbitrary_report_mixture_upper _ hp (prior_sum μ g) _ hq (row_sum μ g) (fun w=>shiftedIndex r 0 (X w))
  rw [←funext (word_mixture μ g)] at hMix
  have hrow (z) : prior μ g z*H (row μ g z) (fun w=>shiftedIndex r 0 (X w)) ≤
      prior μ g z*(H (row μ g z) (fun w=>shiftedIndex r 0 (Y w))+L₀) := by
    by_cases he : prior μ g z=0
    · rw [he,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (hp _)
    have h₀ := translated_grid_cost (row μ g z) (hq z) (row_sum μ g z) X Y bits (shift z) r hr
      (fun w hw i=>by
        have hz : (fun j=>g j (w j))=z := by
          by_contra hh
          have H := joint_atom μ g z w
          rw [if_neg hh] at H
          exact (mul_ne_zero he hw) H
        simpa only [hz] using h w i)
    simpa only [L₀,add_assoc] using h₀
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun z _=>hrow z)
  simp_rw [mul_add] at hsum
  rw [Finset.sum_add_distrib,←Finset.sum_mul,prior_sum,one_mul] at hsum
  exact hMix.trans ((add_le_add_right hsum _).trans_eq (by dsimp only [L₀];ring))
end MultiplicativeConvolutions.PrefixPreservationCost
