import ConditionalPowers.OriginalLengthStarJet
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function
open scoped NNReal RealInnerProductSpace
namespace ConditionalPowers.OriginalLengthStarMaps
open OriginalMixedStarEdges OriginalMixedStarArms OriginalMixedStarMaps OriginalLengthStarJet OriginalLengthStarRows OriginalStarMotion OriginalStarPatchMotion
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem cont (e:Edge Y):Continuous (fun z:Y×Y=>val e z.1 z.2):=by
  cases e with
  | dot=>exact continuous_inner
  | length N C lip nn hom zero J an der=>exact lip.continuous.comp (continuous_snd.sub continuous_fst)
theorem out {s:ℕ} (E:Fin s→Edge Y):Measurable (fun z:(Fin s→Y)×Y=>output E z.1 z.2):=by
  apply (EuclideanSpace.equiv (Fin s) ℝ).symm.continuous.measurable.comp
  apply measurable_pi_lambda;intro i
  have h:Measurable (fun z:(Fin s→Y)×Y=>(z.1 i,z.2)):=((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact (cont (E i)).measurable.comp h
omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem lip {s:ℕ} (E:Fin s→Edge Y) (u:Fin s→Y):LocallyLipschitzOn univ (output E u):=by
  obtain ⟨K,h⟩:=OriginalMixedStarEdges.lip E u
  exact ((EuclideanSpace.equiv (Fin s) ℝ).symm.toContinuousLinearMap.lipschitz.comp h).locallyLipschitz.locallyLipschitzOn
omit [BorelSpace X] in
theorem section' {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (mg:Measurable G) (T:Fin s→X→X) (mt:∀ i,Measurable (T i)) (x:X)
    [MeasurableSpace (X→L[ℝ]V s)] [BorelSpace (X→L[ℝ]V s)]:Measurable (fun a=>mat E G T (a,x)):=by
  letI : MeasurableSpace (X→L[ℝ]ℝ):=borel _
  letI : BorelSpace (X→L[ℝ]ℝ):=⟨rfl⟩
  have ms:=OriginalMixedStarMaps.matrix_section (arm ∘ E) G mg T mt x
  have each (i:Fin s):Measurable (fun a:Fin s→X=>R (arm (E i)) G x (T i (a i))):=by
    let coord:V s→L[ℝ]ℝ:=(ContinuousLinearMap.proj (R:=ℝ) i).comp (EuclideanSpace.equiv (Fin s) ℝ).toContinuousLinearMap
    let L:=(ContinuousLinearMap.compL ℝ X (V s) ℝ) coord
    have eq:(fun a:Fin s→X=>R (arm (E i)) G x (T i (a i)))=fun a=>L (OriginalMixedStarJet.matrix (arm ∘ E) G T (a,x)):=by funext a;ext v;rfl
    rw [eq];exact L.continuous.measurable.comp ms
  have mc (i:Fin s):Measurable (fun a:Fin s→X=>c E G T (a,x) i):=by
    have mp:Measurable (fun a:Fin s→X=>G (T i (a i))):=mg.comp ((mt i).comp (measurable_pi_apply i))
    change Measurable (fun a:Fin s→X=>weight (E i) (G (T i (a i))) (G x))
    cases E i with
    | dot=>exact measurable_const
    | length N C lip nn hom zero J an der=>exact measurable_const.div (measurable_const.mul (lip.continuous.measurable.comp (measurable_const.sub mp)))
  exact (pack (E:=X) s).continuous.measurable.comp (measurable_pi_lambda _ fun i=>(mc i).smul (each i))
#print axioms out
#print axioms section'
end ConditionalPowers.OriginalLengthStarMaps
