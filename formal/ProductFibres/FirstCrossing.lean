import ProductFibres.RefineScale

/-! Finite first crossings from the original invariant measures.
Asynchronous refinement replaces a coding-space stopping assumption. -/
noncomputable section
namespace ProductFibres.Stop
open MeasureTheory Function Set Filter Topology Blocks Splice
open scoped ENNReal

variable {I : Type*} [Fintype I] {X : I → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
  [∀ i, SecondCountableTopology (X i)]
  {J : I → Type*} [∀ i, Fintype (J i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  (p : ∀ i, J i → ℝ≥0∞) (A : ∀ i, J i → X i ≃L[ℝ] X i)
  (b : ∀ i, J i → X i)
  (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
  (c : ∀ i, J i → ℝ) (hA : ∀ i a x, ‖A i a x‖ = c i a * ‖x‖)
  {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
  (hc : ∀ i a, d ≤ c i a) (hc' : ∀ i a, c i a ≤ R)

include hs hA hd hR hc hc'

theorem expand_below {t : ℝ} (ht : 0 < t)
    (z : ∀ i, X i) {g : Frame (∀ i, X i)} (hg : g ∈ subgroup A)
    {r : I → ℝ} (hr : scales g r) (h₁ : ∀ i, t*d ≤ r i) (n : I → ℕ)
    (h₂ : ∀ i, r i * R^(n i) ≤ t) :
    expands ((Measure.pi μ).map (fun x => z + g.val x))
      (fresh (Measure.pi μ) (subgroup A) (max 1 d⁻¹) t) := by
  classical
  generalize hn : ∑ j, n j = N
  induction N using Nat.strong_induction_on generalizing n z g r with
  | h N ih =>
    by_cases he : ∀ j, r j ≤ t
    · exact terminal A _ hd ht z hg hr h₁ he
    push Not at he
    obtain ⟨i,hi⟩ := he
    let f (a : J i) (x : X i) := b i a + A i a x
    have hf (a : J i) : Measurable (f a) :=
      (continuous_const.add (A i a).continuous).measurable
    have hm := Arm.mixture μ i (p i) f hf (hs i)
    have hpush := push (p i) (fun a => Arm.act i (f a)) (fun a => Arm.measurable i (hf a))
      hm (fun x => z + g.val x) (continuous_const.add g.val.continuous).measurable
    refine flatten _ _ _ hpush fun a => ?_
    dsimp only [f]
    rw [affine_step]
    obtain ⟨hlt,hlo,hup⟩ := advance ht hd hR h₁ h₂ hi (hc i a) (hc' i a)
    exact ih _ (hlt.trans_eq hn) _
      ((subgroup A).mul_mem hg (letter_in A i a))
      (refine_scales hr _ (hA i a)) hlo _ hup rfl

theorem crossings (hd' : d ≤ 1) (hR' : R < 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    stopped (Measure.pi μ) (subgroup A) (max 1 d⁻¹) t := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one ht hR'
  have h₁ (i : I) : t*d ≤ 1 := mul_le_one₀ ht' hd.le hd'
  have h₂ (i : I) : 1*R^N ≤ t := by simpa using hN.le
  have hr : scales (1 : Frame (∀ i, X i)) (fun _ => 1) :=
    fun x i => by simp
  have h := expand_below μ p A b hs c hA hd hR hc hc' ht 0
    (Subgroup.one_mem _) hr h₁ (fun _ => N) h₂
  apply finish
  simpa only [Units.val_one,ContinuousLinearMap.one_apply,zero_add,Measure.map_id'] using h

end ProductFibres.Stop
