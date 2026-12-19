import Mathlib.Probability.ProductMeasure
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact prefix/tail splitting for inhomogeneous product measures.
The pullback along a realized calendar changes the coordinate laws,
so the i.i.d. suffix lemma does not suffice. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarInhomogeneousTails

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

theorem product_join {J K : Type*} {X : J⊕K→Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j,Measure (X j)) [∀ j,IsProbabilityMeasure (μ j)] :
    ((Measure.infinitePi (fun j=>μ (Sum.inl j))).prod
      (Measure.infinitePi (fun j=>μ (Sum.inr j)))).map (MeasurableEquiv.sumPiEquivProdPi X).symm =
      Measure.infinitePi μ := by
  apply Measure.eq_infinitePi
  intro s t ht
  let e := MeasurableEquiv.sumPiEquivProdPi X
  let L : Set (∀ j:J,X (Sum.inl j)) := (s.toLeft : Set J).pi (fun j=>t (Sum.inl j))
  let R : Set (∀ j:K,X (Sum.inr j)) := (s.toRight : Set K).pi (fun j=>t (Sum.inr j))
  have hm : MeasurableSet ((s : Set (J⊕K)).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _=>ht i
  have hpre : e.symm ⁻¹' ((s : Set (J⊕K)).pi t)=L ×ˢ R := by
    ext p
    constructor
    · intro h
      exact ⟨fun i hi=>h (Sum.inl i) (by simpa using hi),
        fun i hi=>h (Sum.inr i) (by simpa using hi)⟩
    · intro h i hi
      rcases i with i|i
      · exact h.1 i (by simpa using hi)
      · exact h.2 i (by simpa using hi)
  rw [Measure.map_apply e.symm.measurable hm,hpre,Measure.prod_prod]
  rw [show (Measure.infinitePi (fun j=>μ (Sum.inl j))) L =
    ∏ j ∈ s.toLeft, μ (Sum.inl j) (t (Sum.inl j)) from
      Measure.infinitePi_pi _ fun i _=>ht (Sum.inl i)]
  rw [show (Measure.infinitePi (fun j=>μ (Sum.inr j))) R =
    ∏ j ∈ s.toRight, μ (Sum.inr j) (t (Sum.inr j)) from
      Measure.infinitePi_pi _ fun i _=>ht (Sum.inr i)]
  exact (Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight s (fun i=>(μ i) (t i))).symm

theorem prefix_tail_joint {X : Type*} [MeasurableSpace X]
    (μ : ℕ→Measure X) [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) :
    (Measure.infinitePi μ).map (fun x=>((fun i:Fin n=>x i),(fun i=>x (n+i)))) =
      (Measure.pi (fun i:Fin n=>μ i)).prod (Measure.infinitePi (fun i=>μ (n+i))) := by
  let e := finSumNatEquiv n
  let E := MeasurableEquiv.piCongrLeft (fun _ : ℕ=>X) e
  let S := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n⊕ℕ=>X)
  have hE : (Measure.infinitePi (fun i=>μ (e i))).map E=Measure.infinitePi μ :=
    Measure.infinitePi_map_piCongrLeft μ e
  have hS : ((Measure.infinitePi (fun i:Fin n=>μ i)).prod (Measure.infinitePi (fun i=>μ (n+i)))).map
      S.symm=Measure.infinitePi (fun i=>μ (e i)) :=
    product_join (fun i=>μ (e i))
  have hMap : (fun x : ℕ→X=>((fun i:Fin n=>x i),(fun i=>x (n+i)))) = S ∘ E.symm := by
    funext x
    rfl
  rw [hMap,←Measure.map_map S.measurable E.symm.measurable,←hE,E.map_symm_map,
    ←hS,S.map_map_symm,Measure.infinitePi_eq_pi]

end MultiplicativeConvolutions.CalendarInhomogeneousTails
