import ConditionalPowers.OriginalTaylorCylinder
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalStoppedTaylor
open BandDeletion PhysicalBandDensity LocalizedTail
variable {X E V ι:Type*} [Fintype ι] [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- The affine rescaling uses the actual cylinder center, not a Taylor
value at the untranslated origin. A bounded tail in a stopped frame of
norm ≤1 has radius O(h); the quantitative error paid is O(A h²). -/
theorem choose (basis:OrthonormalBasis ι ℝ V):
    ∃ (φ:SchwartzMap V ℝ) (g:SchwartzMap V ℂ) (L:ℝ≥0∞),(∫ x,φ x)=1 ∧ L<∞ ∧ HasCompactSupport (g:V→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧
      ∀ (μ:Measure X) [IsProbabilityMeasure μ] (code:X→E),Measurable code →
      ∀ R:ℝ,0≤R → (∀ x,‖code x‖≤R) → ∀ (b:E) (C:E→L[ℝ]E),‖C‖≤1 →
      ∀ (x₀:E),‖x₀‖≤R → ∀ h A:ℝ,0<h → 0<A →
      let f:=fun x:X=>b+h • C (code x)
      let z:=b+h • C x₀
      let r:=h*(2*R+1)
      ∀ (F:E→V) (dF:E→E→L[ℝ]V),Measurable F → ∀ K:ℝ,0≤K →
      (∀ u∈ball z r,HasFDerivAt F (dF u) u) →
      (∀ u∈ball z r,‖dF u-dF z‖≤K*‖u-z‖) →
      bandNorm (delta φ A) (μ.map (F ∘ f))≤
        bandNorm (dilated (𝓕⁻ (g:V→ℂ)) (A*h)) ((μ.map code).map ((dF z).comp C))+
          L*ENNReal.ofReal A*ENNReal.ofReal (K*(2*R+1)^2*h^2) := by
  obtain ⟨φ,g,L,hone,hL,hg,hs,H⟩:=OriginalTaylorCylinder.choose (X:=X) basis
  refine ⟨φ,g,L,hone,hL,hg,hs,?_⟩
  intro μ _ code mc R hR hc b C hC x₀ hx₀ h A hh hA f z r F dF mF K hK hd hl
  have mf:Measurable f:=measurable_const.add (measurable_const.smul (C.continuous.measurable.comp mc))
  let Q:=(dF z).comp C
  let y₀:=F z+dF z (b-z)
  have hrad:0<r:=mul_pos hh (by linarith)
  have hx (x:X):f x∈ball z r:=by
    change dist (b+h • C (code x)) (b+h • C x₀)<r
    rw [dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul_of_nonneg hh.le]
    apply (mul_lt_mul_iff_right₀ hh).mpr
    have hn:‖C (code x-x₀)‖≤‖code x-x₀‖:=(C.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans_eq (one_mul _))
    exact hn.trans_lt ((norm_sub_le _ _).trans_lt (by linarith [hc x]))
  have eq (x:X):y₀+h • Q (code x)=F z+dF z (f x-z):=by
    dsimp only [y₀,f,Q];rw [show b+h • C (code x)-z=(b-z)+h • C (code x) by abel,map_add,map_smul,add_assoc];rfl
  have ht (x:X):‖y₀+h • Q (code x)-F (f x)‖ₑ≤ENNReal.ofReal (K*(2*R+1)^2*h^2):=by
    rw [eq,←ofReal_norm_eq_enorm,norm_sub_rev]
    exact ENNReal.ofReal_le_ofReal ((TaylorSmoothing.quadratic_linearization F dF z hrad hK hd hl _ (hx x)).trans_eq (by dsimp only [r];ring))
  have step:=H μ (F ∘ f) (Q ∘ code) (mF.comp mf) (Q.continuous.measurable.comp mc) y₀ h A hh hA _ ht
  rw [Measure.map_map Q.continuous.measurable mc]
  simpa only [measure_univ,mul_one] using step
#print axioms choose
end ConditionalPowers.OriginalStoppedTaylor
