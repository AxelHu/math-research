import MultiplicativeConvolutions.ContinuousEntropyMixture
import MultiplicativeConvolutions.SameKernelGridEntropy

/-! An injective readout on the selected coordinates retains their grid entropy after independent continuously distributed translations. The price is independent of depth, translations and probabilities; the grids are clipped only outside their actual supports. -/
noncomputable section
namespace MultiplicativeConvolutions.IndependentProjectedGrid
open MeasureTheory Filter
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.SameKernelGridEntropy
open MultiplicativeConvolutions.ContinuousEntropyMixture
open scoped Classical
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
theorem independent_translation (A : (I→ℝ)→ₗ[ℝ] (J→ℝ)) (hA : Function.Injective A) :
    ∃ c : ℝ,0≤c ∧ ∀ (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (U : Y→I→ℝ) (Z : X→J→ℝ) (_ : Measurable U) (_ : Measurable Z) (r : ℝ) (K N : ℕ)
      (_ : ∀ᵐ y ∂Q,∀ i,|r*U y i|≤(K:ℝ))
      (_ : ∀ x,∀ᵐ y ∂Q,∀ j,|r*(A (U y) j+Z x j)|≤(N:ℝ)),
      obsEntropy Q (fun y=>floorWord K (fun i=>r*U y i))≤
      obsEntropy (P.prod Q) (fun z=>floorWord N (fun j=>r*(A (U z.2) j+Z z.1 j)))+c:=by
  classical
  let D : (I→ℝ)→ₗ[ℝ] (I→ℝ):=LinearMap.id
  have hk : LinearMap.ker D=LinearMap.ker A:=by rw [LinearMap.ker_eq_bot.mpr hA];exact LinearMap.ker_id
  obtain ⟨c,hc,H⟩:=linear_fibers_bounded_entropy (X:=Y) D A hk
  refine ⟨c,hc,?_⟩
  intro P Q hP hQ U Z hU hZ r K N hK hN
  let g (z : X×Y):=floorWord N (fun j=>r*(A (U z.2) j+Z z.1 j))
  have ham : Measurable (fun y=>A (U y)):=A.continuous_of_finiteDimensional.measurable.comp hU
  have hm : Measurable g:=(measurable_floorWord _).comp (measurable_pi_lambda _ fun j=>measurable_const.mul
    ((((measurable_pi_apply j).comp ham).comp measurable_snd).add (((measurable_pi_apply j).comp hZ).comp measurable_fst)))
  apply sub_le_iff_le_add.mp
  apply product_entropy_mixture P Q g hm
  intro x
  have H' := H Q U hU ham r 0 (fun j=>r*Z x j) K N
    (hK.mono (fun y hy i=>by simpa [D] using abs_le.mp (hy i)))
    ((hN x).mono (fun y hy j=>by simpa only [mul_add] using abs_le.mp (hy j)))
  simpa only [D,LinearMap.id_apply,Pi.zero_apply,add_zero,←mul_add,g,sub_le_iff_le_add'] using (sub_le_comm.mp (abs_le.mp H').2)
end MultiplicativeConvolutions.IndependentProjectedGrid
