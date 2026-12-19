import MultiplicativeConvolutions.SeparableCutQuotient
import MultiplicativeConvolutions.ProductExactSupports
import MultiplicativeConvolutions.LocalToLowerEntropy
/-! The reverse cut for precisely the surviving marginal laws, without global measurability of the readout away from its open domain. -/
noncomputable section
namespace MultiplicativeConvolutions.ReverseCutGeometry
open Set MeasureTheory Filter Topology Metric Module Matrix
open MultiplicativeConvolutions.SeparableCutQuotient MultiplicativeConvolutions.SeparableDifferential
open MultiplicativeConvolutions.QuotientNullLift MultiplicativeConvolutions.ProductExactSupports
open MultiplicativeConvolutions.CutFromPerturbations MultiplicativeConvolutions.WeightedCriterion
open MultiplicativeConvolutions.CoordinateBallEnergy DiagonalDimension
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
theorem reverse_geometry (ν : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (A : Matrix (Fin q) I ℝ) (S : Finset I)
    {Ω : I→Set ℝ} (ho : ∀ i,IsOpen (Ω i)) {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i))
    (w d : I→ℝ) (hd₀ : ∀ i,0≤d i) (hd : ∀ i,d i≤w i) (hl : ∀ i,∀ᵐ x ∂ν i,Tendsto (localSlope (ν i) x) (𝓝[>] 0) (𝓝 (d i)))
    (hcut : (cutRank (column A) S:ℝ)+weight w Sᶜ<q) :
    ((Measure.pi ν).restrict (box Ω)).map (fun x=>eucl (separated A φ x)) ⟂ₘ volume:=by
  let J:=↥(Sᶜ)
  let ρ (j : J):=ν j.val
  obtain ⟨U,hU,hfull,hUdim⟩:=full_product_support ρ (fun j=>d j.val) (fun j=>hl j.val)
  let Y:=U∩box (fun j : J=>Ω j.val)
  have hsum : (∑ j : J,d j.val)≤weight w Sᶜ:=by
    rw [weight,←Finset.sum_attach Sᶜ w]
    exact Finset.sum_le_sum (fun j _=>hd j.val)
  have hr:=dimension A S
  have hr' : (cutRank (column A) S:ℝ)+finrank ℝ (spanA A S)ᗮ=q:=by exact_mod_cast hr
  have hlt : (∑ j : J,d j.val)<finrank ℝ (spanA A S)ᗮ:=by linarith only [hcut,hsum,hr']
  have hposW (i) : 0≤w i:=(hd₀ i).trans (hd i)
  have hcod : 0<finrank ℝ (spanA A S)ᗮ:=by
    have hw : 0≤weight w Sᶜ:=Finset.sum_nonneg (fun i _=>hposW i)
    by_contra! hh
    have hh' : finrank ℝ (spanA A S)ᗮ=0:=Nat.eq_zero_of_le_zero hh
    rw [hh',Nat.cast_zero,add_zero] at hr'
    linarith only [hcut,hr',hw]
  have hdim : dimH Y<finrank ℝ (spanA A S)ᗮ:=by
    apply (dimH_mono (show Y⊆U from inter_subset_left)).trans_lt
    rw [hUdim,←ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hcod)).mpr hlt
  have hproj : MeasurePreserving (fun x : I→ℝ=>fun j : J=>x j.val) (Measure.pi ν) (Measure.pi ρ):=by
    have he:=measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd ν (fun i=>i∈Sᶜ))
    rw [show (Subtype.fintype (fun i=>i∈Sᶜ))=Finset.Subtype.fintype Sᶜ from Subsingleton.elim _ _] at he
    exact he
  have hgood : ∀ᵐ x ∂Measure.pi ν,(fun j : J=>x j.val)∈U:=hproj.quasiMeasurePreserving.ae (ae_iff.mpr hfull)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin q)):=(spanA A S)ᗮ
  let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)):=(stdOrthonormalBasis ℝ W).repr
  let Q:=(e.toLinearEquiv.toLinearMap).comp (quotient A S).toLinearMap
  have hdim' : dimH Y<finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ W))):=by simpa only [finrank_euclideanSpace,Fintype.card_fin] using hdim
  apply singular_of_small_factor _ volume volume Q (e.surjective.comp (onto A S)) _
    ((continuous_eucl.comp_continuousOn (analytic A hf).continuousOn).aemeasurable (open_box ho).measurableSet)
    (e ∘ survivor A S φ) Y hdim'
  · intro y hy
    obtain ⟨K,t,ht,hK⟩:=regular_survivor A S hf (mem_box.mp hy.2)
    exact ⟨_,t,mem_nhdsWithin_of_mem_nhds ht,e.isometry.lipschitz.comp_lipschitzOnWith hK⟩
  · filter_upwards [ae_restrict_of_ae hgood,ae_restrict_mem (μ:=Measure.pi ν) (open_box ho).measurableSet] with x hx hΩ
    exact ⟨fun j : J=>x j.val,⟨hx,mem_box.mpr (fun j=>mem_box.mp hΩ j.val)⟩,congrArg e (factor A S φ x).symm⟩
end MultiplicativeConvolutions.ReverseCutGeometry
