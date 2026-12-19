import ConditionalPowers.RealSimultaneousHistory
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
open scoped Classical
namespace ConditionalPowers.WholePrefixDeletion
open RealStopTree
variable {X : Type*} [MeasurableSpace X] {V : ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

def event (W : ∀ n,X→V n) (n : ℕ) {μ : Measure X} (S : Finset (Live μ W n)) : Set X :=
  W n ⁻¹' ((↑(S.image Subtype.val)):Set (V n))

omit [∀ n,Fintype (V n)] in
theorem event_meas (μ : Measure X) (W : ∀ n,X→V n) (hw : ∀ n,Measurable (W n))
    (n : ℕ) (S : Finset (Live μ W n)) : MeasurableSet (event W n S) :=
  hw n (Finset.measurableSet _)

omit [∀ n,Fintype (V n)] in
theorem event_mass (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n) (hw : ∀ n,Measurable (W n))
    (n : ℕ) (S : Finset (Live μ W n)) : μ.real (event W n S)=∑ i∈S,weight μ W n i.val := by
  have H := sum_measureReal_preimage_singleton (μ:=μ) (f:=W n) (S.image Subtype.val) (fun _ _=>hw n (measurableSet_singleton _))
  rw [Finset.sum_image (fun _ _ _ _ e=>Subtype.ext e)] at H
  exact H.symm

/-- Delete WHOLE original terminal prefixes, before looking at a ball.
Zero-mass words need not be realizable; they cost no mass in a test.
The target can be any set of addresses, including arbitrary suffixes. -/
theorem restricted_test (μ : Measure X) [IsProbabilityMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (n : ℕ) (bad hit : Finset (Live μ W n)) (E : Set X)
    (hh : ∀ (x:X) (i:Live μ W n),W n x=i.val → x∈E → i∉bad → i∈hit) :
    (μ.restrict (event W n bad)ᶜ).real E ≤ ∑ i∈hit,weight μ W n i.val := by
  let good := event (μ:=μ) W n univ
  have hg : μ.real good=1 := (event_mass μ W hw n univ).trans (RealSimultaneousHistory.live_mass μ W hw n)
  have hz : μ goodᶜ=0 := by
    have he := measureReal_compl (μ:=μ) (event_meas μ W hw n univ)
    rw [show μ.real (event (μ:=μ) W n univ)=1 from hg,probReal_univ,sub_self] at he
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
  have hs : E∩(event W n bad)ᶜ⊆event W n hit ∪ goodᶜ := by
    intro x hx
    by_cases h:x∈good
    · left
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show W n x∈Finset.univ.image (Subtype.val : Live μ W n→V n) from h)
      have hb : i∉bad := fun a=>hx.2 (show W n x∈bad.image Subtype.val from Finset.mem_image.mpr ⟨i,a,hi⟩)
      exact Finset.mem_image.mpr ⟨i,hh x i hi.symm hx.1 hb,hi⟩
    · exact Or.inr h
  have hle := (measure_mono (μ:=μ) hs).trans (measure_union_le _ _)
  rw [hz,add_zero] at hle
  rw [measureReal_restrict_apply' (event_meas μ W hw n bad).compl,←event_mass μ W hw n hit]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle
#print axioms restricted_test
end ConditionalPowers.WholePrefixDeletion
