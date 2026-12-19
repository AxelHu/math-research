import PeakFlat.NormalizedFamilyEnergy
import PeakFlat.ActualCentralPositivity
import Mathlib.Tactic

/-! Real cardinality normalization of the manuscript's fixed block
family, with a uniform signed-window lower and upper bound. -/
noncomputable section
namespace PeakFlat.FamilyCentralEnvelope
open MeasureTheory Measure Filter Metric Module
open NormalizedSimilarityFamily NormalizedFamilyEnergy ActualArray ActualCentralPositivity
open ActualFourierLaw FourierCollision CenteredTaylor ScaledCutoffDerivatives SignedFourierTransport
open scoped ENNReal RealInnerProductSpace SchwartzMap

variable {V W I : Type*} [Fintype I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Nontrivial V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W]

instance index_nonempty_succ (n : ℕ) : Nonempty (index (I:=I) (n+1)) :=
  ⟨⟨0,Classical.choice (inferInstance : Nonempty I)⟩⟩

omit [Nonempty I] in
theorem card_index (m : ℕ) : (Fintype.card (index (I:=I) m):ℝ)=(Fintype.card I:ℝ)*(m:ℝ) := by
  exact_mod_cast (show Fintype.card (index (I:=I) m)=Fintype.card I*m by
    simp [index,Fintype.card_sigma,mul_comm])

theorem sqrt_card_index (m : ℕ) :
    Real.sqrt (Fintype.card (index (I:=I) m):ℝ)=Real.sqrt (Fintype.card I)*Real.sqrt (m:ℝ) := by
  rw [card_index,Real.sqrt_mul (by positivity)]

theorem sqrt_card_index_pos : 0<Real.sqrt (Fintype.card I) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem div_sqrt_card_index (D : ℝ) (m : ℕ) :
    (D*Real.sqrt (Fintype.card I))/Real.sqrt (Fintype.card (index (I:=I) m):ℝ)=D/Real.sqrt (m:ℝ) := by
  rw [sqrt_card_index,mul_comm D,mul_div_mul_left _ _ (sqrt_card_index_pos (I:=I)).ne']

theorem cutoff_sqrt_card_index (K : ℝ) (m : ℕ) :
    (K/Real.sqrt (Fintype.card I))*Real.sqrt (Fintype.card (index (I:=I) m):ℝ)=K*Real.sqrt (m:ℝ) := by
  rw [sqrt_card_index,←mul_assoc,div_mul_cancel₀ _ (sqrt_card_index_pos (I:=I)).ne']

theorem cardinality_family_tends :
    Tendsto (fun n : ℕ=>(Fintype.card (index (I:=I) (n+1)):ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b=>?_
  have hN : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop (b/(Fintype.card I:ℝ))] with n hn
  rw [card_index,Nat.cast_succ,mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hn

theorem family_central_and_global (ν : Measure V) [IsProbabilityMeasure ν]
    (B : I→V→L[ℝ] W) {a : ℝ} (ha : 0<a)
    (hB : ∀ y≠0,∃ i,(B i).adjoint y≠0)
    (hSpan : Submodule.span ℝ ν.support=⊤)
    (hDiff : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    (hStrict : ∀ z : V,z≠0 → ‖fourier ν z‖<1)
    {Q Qd K : ℝ} (hQ : 0<Q) (hQd : 0≤Qd) (hK : 0<K)
    (hν : ∀ᵐ x ∂ν,‖x‖≤Q) (hdν : ∀ᵐ x ∂differenceLaw ν,‖x‖≤Qd)
    (hCenter : ∀ v : V,(∫ x,phaseArg v x ∂ν)=0)
    (χ : 𝓢(W,ℂ)) (hχ : ∀ u,‖u‖≤1 → χ u=1) (hχ₁ : ∀ u,‖χ u‖≤1)
    (hχ₀ : ∀ u,2≤‖u‖ → χ u=0) (R₀ : ℝ) :
    ∃ c>0,∃ M>0,∀ᶠ n : ℕ in atTop,∀ X : Family (V:=V) (I:=I) a (n+1),∀ y,
      ‖band (dilatedCutoff χ (K*Real.sqrt ((n:ℝ)+1))) (arrayLaw ν (array B X)) y‖≤M ∧
      (‖y‖≤R₀ →
        c≤(band (dilatedCutoff χ (K*Real.sqrt ((n:ℝ)+1))) (arrayLaw ν (array B X)) y).re) := by
  obtain ⟨D,hD,E₁,hE₁,E₂,hE₂,hBounds⟩ := family_uniform_energy B ha hB
  let K' := K/Real.sqrt (Fintype.card I)
  have hK' : 0<K' := div_pos hK (sqrt_card_index_pos)
  let D' := D*Real.sqrt (Fintype.card I)
  have hD' : 0<D' := mul_pos hD (sqrt_card_index_pos)
  have hOp (n : ℕ) (X : Family (V:=V) (I:=I) a (n+1)) (j : index (I:=I) (n+1)) :
      ‖(array B X j).adjoint‖≤D'/Real.sqrt (Fintype.card (index (I:=I) (n+1)):ℝ) := by
    rw [LinearIsometryEquiv.norm_map,div_sqrt_card_index]
    exact (hBounds _ (Nat.succ_pos n) X).1 j
  obtain ⟨c,hc,M,hM,H⟩ := actual_central_position_and_bound_for_card_tending ν hSpan hDiff hStrict
    hQ hQd hD' hE₁ hE₂ hK' hν hdν hCenter (fun _=>array B) hOp
    (fun n X y=>((hBounds _ (Nat.succ_pos n) X).2 y).1)
    (fun n X y=>((hBounds _ (Nat.succ_pos n) X).2 y).2)
    χ hχ hχ₁ hχ₀ R₀ cardinality_family_tends
  refine ⟨c,hc,M,hM,H.mono ?_⟩
  intro n hn X y
  have h := hn X y
  dsimp only [K'] at h
  simpa only [cutoff_sqrt_card_index,Nat.cast_succ] using h

#print axioms family_central_and_global
end PeakFlat.FamilyCentralEnvelope
