import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

/-!
# Fibre estimates with arbitrary overlapping prefixes

The law on addresses need not be independent and the observation need
not be injective. A summable L¹ smoothing error averaged over prefixes
gives an eventual pointwise upper bound at the observed value, along the
actual chain of prefixes. No cardinality estimate for these prefixes is
needed.
-/

open MeasureTheory Filter
namespace PinnedBands

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]
  {ν : Measure Y} {μ : Measure Ω}

theorem high_integral {f g : Y → ℝ} {B : ℝ}
    (hm : Measurable f) (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ y, g y ≤ B) :
    (∫ y in {z | 2 * B < f z}, f y ∂ν) ≤ 2 * ∫ y, ‖f y - g y‖ ∂ν := by
  have hs : MeasurableSet {z | 2 * B < f z} := measurableSet_lt measurable_const hm
  have hi := ((hf.sub hg).norm.const_mul (2 : ℝ))
  rw [← integral_const_mul]
  refine (integral_mono_ae hf.integrableOn hi.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem hs] with y hy
    change 2 * B < f y at hy
    change f y ≤ 2 * ‖f y - g y‖
    rw [Real.norm_eq_abs]
    linarith [h y, le_abs_self (f y - g y)]
  · exact setIntegral_le_integral hi (Eventually.of_forall fun y =>
      mul_nonneg (by norm_num) (norm_nonneg _))

theorem one_stop [IsFiniteMeasure μ] {I : Type*} [Fintype I]
    (P : Ω → I) (F : Ω → Y) (p : I → ℝ) (f g : I → Y → ℝ)
    (B : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) ν)
    (hg : ∀ i, Integrable (g i) ν) (h : ∀ i y, g i y ≤ B)
    (hlaw : ∀ (i : I) (S : Set Y), MeasurableSet S →
      μ.real {x | P x = i ∧ F x ∈ S} = p i * ∫ y in S, f i y ∂ν) :
    μ.real {x | 2 * B < f (P x) (F x)} ≤
      2 * ∑ i, p i * ∫ y, ‖f i y - g i y‖ ∂ν := by
  let S (i : I) := {y | 2 * B < f i y}
  let T (i : I) := {x | P x = i ∧ F x ∈ S i}
  have hsub : {x | 2 * B < f (P x) (F x)} ⊆ ⋃ i, T i :=
    fun x hx => Set.mem_iUnion.mpr ⟨P x,rfl,hx⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le T).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs : MeasurableSet (S i) := measurableSet_lt measurable_const (hm i)
  dsimp only [T]
  rw [hlaw i (S i) hs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (high_integral (hm i) (hf i) (hg i) (h i)) (hp i)

theorem along_prefixes [IsFiniteMeasure μ]
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (P : ∀ n, Ω → I n) (F : Ω → Y) (p : ∀ n, I n → ℝ)
    (f g : ∀ n, I n → Y → ℝ) (B : ℕ → ℝ)
    (hp : ∀ n i, 0 ≤ p n i)
    (hm : ∀ n i, Measurable (f n i)) (hf : ∀ n i, Integrable (f n i) ν)
    (hg : ∀ n i, Integrable (g n i) ν) (h : ∀ n i y, g n i y ≤ B n)
    (hlaw : ∀ n (i : I n) (S : Set Y), MeasurableSet S →
      μ.real {x | P n x = i ∧ F x ∈ S} = p n i * ∫ y in S, f n i y ∂ν)
    (hs : Summable fun n => ∑ i, p n i * ∫ y, ‖f n i y - g n i y‖ ∂ν) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n (P n x) (F x) ≤ 2 * B n := by
  let T (n : ℕ) := {x | 2 * B n < f n (P n x) (F x)}
  have hsum : Summable fun n => μ.real (T n) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_ (hs.mul_left 2)
    intro n
    exact one_stop (P n) F (p n) (f n) (g n) (B n)
      (hp n) (hm n) (hf n) (hg n) (h n) (hlaw n)
  have hfin : (∑' n, μ (T n)) ≠ ⊤ := by
    have hsum' := ENNReal.ofReal_tsum_of_nonneg
      (fun n => show 0 ≤ μ.real (T n) from measureReal_nonneg) hsum
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at hsum'
    rw [← hsum']
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with x hx
  filter_upwards [hx] with n hn
  exact le_of_not_gt hn


/-- On a fixed fibre, pass from selected prefix weights to a ball
bound. The original ball test is on addresses; its enlargement contains
the entire prefix of every address passing that test. -/
theorem conditional_ball [IsFiniteMeasure μ] {κ : Measure Ω} [IsFiniteMeasure κ]
    {I : Type*} [Fintype I] (P : Ω → I) (S T U : Set Ω)
    (a : I → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hm : ∀ i, MeasurableSet {x | P x = i})
    (hκ : ∀ i, κ.real {x | P x = i} = a i * μ.real {x | P x = i})
    (ha : ∀ x ∈ T, a (P x) ≤ B)
    (hex : ∀ x ∈ S, ∀ y, P x = P y → y ∈ U) :
    κ.real (S ∩ T) ≤ B * μ.real U := by
  classical
  let good := Finset.univ.filter (fun i => ∃ x ∈ S ∩ T, P x = i)
  let C (i : I) := {x | P x = i}
  have hd : Set.PairwiseDisjoint (↑good) C := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun x hx hy =>
      h ((show P x = i from hx).symm.trans hy)
  have h₁ : S ∩ T ⊆ ⋃ i ∈ good, C i := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨P x,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,x,hx,rfl⟩,rfl⟩
  have h₂ : (⋃ i ∈ good, C i) ⊆ U := by
    intro y hy
    obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨x,hx,hxi⟩ := (Finset.mem_filter.mp hi).2
    exact hex x hx.1 y (hxi.trans (show P y = i from hyi).symm)
  apply (measureReal_mono h₁ (measure_ne_top κ _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono h₂ (measure_ne_top μ _)) hb)
  rw [measureReal_biUnion_finset hd (fun i _ => hm i),
    measureReal_biUnion_finset hd (fun i _ => hm i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨x,hx,hxi⟩ := (Finset.mem_filter.mp hi).2
  have hi' := ha x hx.2
  rw [hxi] at hi'
  dsimp only [C]
  rw [hκ i]
  exact mul_le_mul_of_nonneg_right hi' measureReal_nonneg

end PinnedBands
