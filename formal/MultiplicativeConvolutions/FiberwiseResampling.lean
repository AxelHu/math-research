import MultiplicativeConvolutions.RepresentativeDiscard
/-! Resample fresh noise on every fine fiber inside a saturated coarse event. The representative need not be independent of its fine key. -/
noncomputable section
namespace MultiplicativeConvolutions.FiberwiseResampling
open Set MeasureTheory
open MultiplicativeConvolutions.RepresentativeDiscard
open scoped ENNReal
variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace J]
  [Countable J] [MeasurableSingletonClass J]
theorem original_mixture (P : Measure X) [IsFiniteMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (k : X→J) (hk : Measurable k) (f : X→Z) (hf : Measurable f) (T : X→Y→Z)
    (hm : Measurable (fun xy : X×Y=>T xy.1 xy.2)) (hsame : ∀ x x',k x=k x'→T x=T x')
    (hcell : ∀ x,(P.restrict {v | k v=k x}).map f=P {v | k v=k x} • Q.map (T x))
    (A : Set X) (hA : MeasurableSet A) (hsat : ∀ x∈A,∀ y,k y=k x→y∈A) :
    ((condition P A).prod Q).map (fun xy=>T xy.1 xy.2)=(condition P A).map f := by
  classical
  let D (j : J) : Set X:=A∩k ⁻¹' {j}
  have hd (j) : MeasurableSet (D j):=hA.inter (hk (measurableSet_singleton j))
  have hdis : Pairwise (Function.onFun Disjoint D):=by
    intro i j hij
    exact Set.disjoint_left.mpr (fun x hx hy=>hij (hx.2.symm.trans hy.2))
  have hu : (⋃ j,D j)=A:=by ext x;simp [D]
  have partition : P.restrict A=Measure.sum (fun j=>P.restrict (D j)):=hu ▸ Measure.restrict_iUnion hdis hd
  rw [condition,Measure.prod_smul_left,Measure.map_smul,Measure.map_smul]
  apply congrArg (fun M : Measure Z=>(P A)⁻¹ • M)
  rw [partition,Measure.prod_sum_left,Measure.map_sum hm.aemeasurable,Measure.map_sum hf.aemeasurable]
  apply congrArg Measure.sum
  funext j
  by_cases hx : (D j).Nonempty
  · obtain ⟨x,hx⟩:=hx
    have hDj : D j={v | k v=k x}:=by
      ext v
      exact ⟨fun h=>h.2.trans hx.2.symm,fun h=>⟨hsat x hx.1 v h,h.trans hx.2⟩⟩
    have hs : Measurable (T x):=hm.comp (measurable_const.prodMk measurable_id)
    have hmem : ∀ᵐ p : X×Y ∂(P.restrict (D j)).prod Q, p.1∈D j:=
      (Measure.ae_prod_iff_ae_ae (measurable_fst (hd j))).2 ((ae_restrict_mem (hd j)).mono (fun x hx=>Filter.Eventually.of_forall (fun _=>hx)))
    have he:=Measure.map_congr (mβ:=inferInstanceAs (MeasurableSpace Z)) (hmem.mono (fun p hp=>congrFun (hsame p.1 x (hp.2.trans hx.2.symm)) p.2))
    calc
      _ = ((P.restrict (D j)).prod Q).map (T x ∘ Prod.snd):=he
      _ = (((P.restrict (D j)).prod Q).map Prod.snd).map (T x):=(Measure.map_map hs measurable_snd).symm
      _ = (P.restrict (D j)).map f:=by rw [Measure.map_snd_prod,Measure.map_smul,Measure.restrict_apply_univ,hDj,←hcell]
  · simp [Set.not_nonempty_iff_eq_empty.mp hx]
end MultiplicativeConvolutions.FiberwiseResampling
