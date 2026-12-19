import ConditionalPowers.PinSlabRecurrence

/-! Exact iteration of a finite affine probability equation. All
branches remain invertible, even when their translations coincide. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory StoppedDoubleDeletion
open scoped ENNReal

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] in
theorem map_mixture (μ : Measure X) (p : I → ℝ) (f : I → X → X)
    (hf : ∀ i, Measurable (f i)) (hm : μ = mixture p μ f)
    (g : X → X) (hg : Measurable g) :
    μ.map g = ∑ i, ENNReal.ofReal (p i) • μ.map (g ∘ f i) := by
  apply (congrArg (fun ν : Measure X => ν.map g) hm).trans
  unfold mixture
  rw [← Measure.sum_fintype, Measure.map_sum hg.aemeasurable, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_smul, Measure.map_map hg (hf i)]

theorem iterate (μ : Measure X) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (b : I → X) (A : I → X →L[ℝ] X)
    (ha : ∀ i, Function.Surjective (A i)) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i, ‖A i‖ ≤ c)
    (hm : μ = mixture p μ (fun i x => b i + A i x)) (n : ℕ) :
    ∃ (q : (Fin n → I) → ℝ) (z : (Fin n → I) → X) (B : (Fin n → I) → X →L[ℝ] X),
      (∀ w, 0 ≤ q w) ∧ ∑ w, q w = 1 ∧ (∀ w, Function.Surjective (B w)) ∧
      (∀ w, ‖B w‖ ≤ c^n) ∧ μ = mixture q μ (fun w x => z w + B w x) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 1,fun _ => 0,fun _ => ContinuousLinearMap.id ℝ X,
      fun _ => zero_le_one,by simp,fun _ => Function.surjective_id,?_,?_⟩
    · intro w
      rw [pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
    · simp [mixture,show (fun x : X => x) = id from rfl]
  | succ n ih =>
    obtain ⟨q,z,B,hq,hq',hb,hb',hμ⟩ := ih
    let t := fun w : Fin (n+1) → I => fun j : Fin n => w j.succ
    refine ⟨fun w => p (w 0)*q (t w),fun w => b (w 0) + A (w 0) (z (t w)),
      fun w => (A (w 0)).comp (B (t w)), fun _ => mul_nonneg (hp _) (hq _),?_,
      fun w => (ha _).comp (hb _),?_,?_⟩
    · rw [← (Fin.consEquiv (n:=n) (fun _ => I)).sum_comp, Fintype.sum_prod_type]
      simp only [t, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
        ← Finset.mul_sum, hq', mul_one, hs]
    · intro w
      rw [pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hA _) (hb' _) (norm_nonneg _) hc)
    · apply hm.trans
      unfold mixture
      rw [← (Fin.consEquiv (n:=n) (fun _ => I)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he := map_mixture μ q (fun w x => z w + B w x)
        (fun w => (continuous_const.add (B w).continuous).measurable) hμ
        (fun x => b i + A i x) (continuous_const.add (A i).continuous).measurable
      dsimp only
      rw [he, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [t,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,ENNReal.ofReal_mul (hp _),
        smul_smul,ContinuousLinearMap.comp_apply, Function.comp_def,map_add,add_assoc]

end ConditionalPowers.PinSlab
