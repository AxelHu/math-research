import PeakFlat.Bridge.GridOffsets
import PeakFlat.CenteredLaw
import PeakFlat.ScaledSimilarityClosure

/-! Compact support and a valid centering are consequences of the
contractive fixed-point equation. The estimate uses increasing balls
whose masses are forced to be constant by the equation. -/

noncomputable section
namespace PeakBridge
open MeasureTheory Measure Filter Topology PeakFlat.CenteredLaw PeakFlat.ScaledSimilarityClosure
  PeakFlat.FourierGaugeTranslation Grid
open scoped ENNReal NNReal

variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
theorem support_bound (ν : Measure V) [IsProbabilityMeasure ν]
    (A : I → V →L[ℝ] V) (b : I → V) (p : I → ℝ)
    (hp : ∀ i, 0≤p i) (hm : ∑ i, p i=1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => A i x+b i))
    {β : ℝ} (hb : 0≤β) (hb₁ : β<1) (hA : ∀ i, ‖A i‖≤β) :
    ∃ Q : ℝ≥0, 0 < Q ∧ ∀ x∈ν.support, ‖x‖≤(Q:ℝ) := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => ‖b i‖)).bddAbove
  let R := (max M 0 + 1)/(1-β)
  have hβ := sub_pos.mpr hb₁
  have hR : 0 < R := div_pos (by have := le_max_right M 0; linarith) hβ
  have hgap : R*(1-β) = max M 0 + 1 := div_mul_cancel₀ _ hβ.ne'
  let B (n : ℕ) := {x : V | ‖x‖ ≤ R+n}
  have hc (n : ℕ) : IsClosed (B n) := isClosed_le continuous_norm continuous_const
  have hB (n : ℕ) (i : I) : B (n+1) ⊆ (fun x => A i x+b i) ⁻¹' B n := by
    intro x hx
    change ‖x‖ ≤ R+((n+1:ℕ):ℝ) at hx
    push_cast at hx
    change ‖A i x+b i‖ ≤ R+n
    refine (norm_add_le _ _).trans ?_
    have h₁ := ((A i).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (hA i) (norm_nonneg x)).trans (mul_le_mul_of_nonneg_left hx hb))
    have h₂ : ‖b i‖ ≤ max M 0 := (hM (Set.mem_range_self i)).trans (le_max_left _ _)
    nlinarith only [h₁,h₂,hgap,hb₁,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hβ.le]
  have hmass : ∑ i, ENNReal.ofReal (p i)=1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hm,ENNReal.ofReal_one]
  have hstep (n : ℕ) : ν (B (n+1)) ≤ ν (B n) := by
    calc
      _ = ∑ i, ENNReal.ofReal (p i) * ν (B (n+1)) := by rw [← Finset.sum_mul,hmass,one_mul]
      _ ≤ (∑ i, ENNReal.ofReal (p i) • ν.map (fun x => A i x+b i)) (B n) := by
        rw [Measure.finset_sum_apply]
        apply Finset.sum_le_sum
        intro i _
        rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) (hc n).measurableSet]
        exact mul_le_mul_of_nonneg_left (measure_mono (μ:=ν) (hB n i)) bot_le
      _ = _ := congrArg (fun μ : Measure V => μ (B n)) hν.symm
  have hmono : Monotone B := by
    intro i j hij x hx
    exact (show ‖x‖ ≤ R+i from hx).trans (by gcongr)
  have hU : (⋃ n, B n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖-R)
    exact Set.mem_iUnion.mpr ⟨n,show ‖x‖≤R+n by linarith⟩
  have hfull : ν (B 0) = 1 := by
    apply le_antisymm prob_le_one
    rw [← measure_univ (μ:=ν),← hU,hmono.measure_iUnion]
    apply iSup_le
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hstep n).trans ih
  have hmem : B 0 ∈ ae ν := mem_ae_iff.mpr ((prob_compl_eq_zero_iff (hc 0).measurableSet).mpr hfull)
  refine ⟨⟨R,hR.le⟩,hR,fun x hx => ?_⟩
  have H : ‖x‖≤R+((0:ℕ):ℝ) := support_subset_of_isClosed (hc 0) hmem hx
  simpa only [Nat.cast_zero,add_zero] using H

omit [FiniteDimensional ℝ V] in
theorem span_translate (ν : Measure V) (c : V) (hSpan : affineSpan ℝ ν.support=⊤) :
    affineSpan ℝ (translate ν c).support=⊤ := by
  let e := AffineEquiv.constVAdd ℝ V c
  have hs : e.toAffineMap '' ν.support ⊆ (translate ν c).support := by
    rintro _ ⟨x,hx,rfl⟩
    change c+x ∈ (translate ν c).support
    rw [add_comm,mem_support_iff_forall]
    intro U hU
    rw [translate_apply]
    exact (mem_support_iff_forall x).mp hx _ (continuousAt_id.add continuousAt_const hU)
  apply top_unique
  exact (AffineMap.span_eq_top_of_surjective e.toAffineMap e.surjective hSpan).ge.trans
    (affineSpan_mono ℝ hs)

theorem centered_mean_zero (ν : Measure V) [IsProbabilityMeasure ν] {R : ℝ}
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (v : V) :
    (∫ x, inner ℝ v x ∂translate ν (-mean ν)) = 0 := by
  have hId : Integrable (fun x : V => x) ν := (integrable_const R).mono' (by fun_prop) hR
  have h : Integrable (fun x => x + -mean ν) ν := hId.add (integrable_const (-mean ν))
  have H : (∫ x : V, x + -mean ν ∂ν)=0 := by
    rw [integral_add hId (integrable_const _),integral_const,probReal_univ,one_smul]
    exact add_neg_cancel (mean ν)
  have he := integral_map_equiv (μ:=ν) (MeasurableEquiv.addRight (-mean ν)) (fun x => inner ℝ v x)
  apply he.trans
  exact ((innerSL ℝ v).integral_comp_comm h).trans (by rw [H,map_zero])

end PeakBridge
