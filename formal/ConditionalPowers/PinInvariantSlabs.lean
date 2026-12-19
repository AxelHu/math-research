import ConditionalPowers.PinAffineIterations
import ConditionalPowers.PinProductSlabs
import ConditionalPowers.PinEscape
import ProductFibres.InvariantSupport

/-! Uniform scalar slab decay for full affine invariant probability laws.
The only geometric hypotheses are contractivity, invertibility and
full affine span of the support. No coding or moment bound is an input. -/
noncomputable section
namespace ConditionalPowers.PinSlab
open MeasureTheory StoppedDoubleDeletion Set Filter Topology Metric
open scoped ENNReal

variable {I X : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]

def Full (μ : Measure X) : Prop :=
  ∀ L : X →L[ℝ] ℝ, ‖L‖ = 1 → ∃ x y : μ.support, L x ≠ L y

set_option maxHeartbeats 650000 in
theorem invariant (μ : Measure X) [IsProbabilityMeasure μ] (p : I → ℝ≥0∞)
    (b : I → X) (A : I → X →L[ℝ] X)
    (ha : ∀ i, Function.Surjective (A i)) (hc : ∀ i, ‖A i‖ < 1)
    (hm : μ = ∑ i, p i • μ.map (fun x => b i + A i x))
    (hfull : Full μ) : HasSlabs μ := by
  have hf : ∀ i, Measurable (fun x => b i + A i x) :=
    fun i => (continuous_const.add (A i).continuous).measurable
  have hs : ∑ i, p i = 1 := by
    have h := congrArg (fun ν : Measure X => ν univ) hm
    have hu (i : I) : μ.map (fun x => b i + A i x) univ = 1 := by
      rw [Measure.map_apply (hf i) MeasurableSet.univ, preimage_univ, measure_univ]
    simpa only [measure_univ, Measure.finset_sum_apply, Measure.smul_apply, hu, smul_eq_mul,
      mul_one] using h.symm
  have hfin (i) : p i ≠ ∞ :=
    ne_of_lt ((Finset.single_le_sum (f:=p) (fun j _ => bot_le) (Finset.mem_univ i)).trans_lt
      (hs.trans_lt ENNReal.one_lt_top))
  let q := fun i => (p i).toReal
  have hq : ∑ i, q i = 1 := by
    unfold q
    rw [← ENNReal.toReal_sum (fun i _ => hfin i), hs, ENNReal.toReal_one]
  have hmixture : μ = mixture q μ (fun i x => b i + A i x) := by
    simpa only [mixture,q,ENNReal.ofReal_toReal (hfin _)] using hm
  obtain ⟨ε,he,he',hε⟩ := positive_min (fun i => 1 - ‖A i‖)
  let u := 1-ε
  have hu : 0 ≤ u := sub_nonneg.mpr he'.le
  have hu' : u < 1 := sub_lt_self _ he
  have hau (i : I) : ‖A i‖ ≤ u := by
    have h := hε i (sub_pos.mpr (hc i))
    unfold u
    linarith
  let B := ∑ i, ‖b i‖
  have hb (i : I) : ‖b i‖ ≤ B :=
    Finset.single_le_sum (f:=fun j => ‖b j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨R,hR⟩ := ProductFibres.Stop.bounded_law p _ hf hm hu hu' (B:=B)
    (fun i x => (norm_add_le _ _).trans
      (add_le_add (hb i) (((A i).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hau i) (norm_nonneg _)))))
  have hr : ∀ᵐ x ∂μ, ‖x‖ ≤ R := by simpa using hR
  obtain ⟨δ,hd,hsep⟩ := separation (fun z : μ.support => z.val) hfull
  have hlim : Tendsto (fun n : ℕ => u^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu hu').mul_const R
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hd)).exists
  obtain ⟨w,t,D,hw,hw',hD,hD',heq⟩ :=
    iterate μ q (fun _ => ENNReal.toReal_nonneg) hq b A ha hu hau hmixture n
  obtain ⟨S,α,hS,hα,bound⟩ := recurrence μ w hw hw' t D (fun j _ => hD j) heq hd (by
    intro L hL c
    obtain ⟨z,hz⟩ := hsep L hL c
    exact support_escape μ (pow_nonneg hu n) hr (le_of_lt hn) w hw t D hD' heq L hL c
      z.val z.property hz)
  exact ⟨S,α,hS,hα,fun L hL c r h _ => bound L hL c r h⟩

theorem product {J : Type*} [Fintype J] [DecidableEq J] {T : J → Type*}
    [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
    [∀ j, FiniteDimensional ℝ (T j)] [∀ j, MeasurableSpace (T j)]
    [∀ j, BorelSpace (T j)] [∀ j, SecondCountableTopology (T j)]
    {W : J → Type*} [∀ j, Fintype (W j)]
    (ν : ∀ j, Measure (T j)) [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, W j → ℝ≥0∞) (b : ∀ j, W j → T j) (A : ∀ j, W j → T j →L[ℝ] T j)
    (ha : ∀ j i, Function.Surjective (A j i)) (hc : ∀ j i, ‖A j i‖ < 1)
    (hm : ∀ j, ν j = ∑ i, p j i • (ν j).map (fun x => b j i + A j i x))
    (hfull : ∀ j, Full (ν j)) : HasSlabs (Measure.pi ν) :=
  independent ν (fun j => invariant (ν j) (p j) (b j) (A j) (ha j) (hc j) (hm j) (hfull j))

#print axioms invariant
#print axioms product
end ConditionalPowers.PinSlab
