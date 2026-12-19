import ProductFibres.CutPrefix
import ProductFibres.LayerScales
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Common enlargements of the radii. The cost is governed by the
largest requested exponent, independently of target dimensions. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Filter Metric Set
open scoped ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {Y : I → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  {μ : Measure E} [IsProbabilityMeasure μ]
  {u : I → ℝ} {S : ∀ i, Set (E →L[ℝ] Y i)} {ρ : ℝ}

/-- For L ≤ R^(1-ρ), common enlargement costs at most L^D for any
upper bound D on the requested exponents. For unrestricted L ≥ 1 the
same conclusion holds when D ≥ 0 and (1-ρ)D bounds all exponents. -/
theorem partitions.enlarged (hρ : 0 ≤ ρ) (h : partitions μ S u ρ) :
    ∃ H B a : ℝ, 0 < H ∧ 0 < B ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
      ∀ P : ∀ i, E →L[ℝ] Y i, (∀ i, P i ∈ S i) →
      ∃ ξ : Measure E, ξ ≤ μ ∧ 1 - ξ.real univ ≤ H*R^(-a) ∧
        ∀ (order : I → ℕ) (width : I → ℝ), (∀ i, 0 ≤ width i) → (∑ i, width i) = 1 →
          ∀ (y : ∀ i, Y i) (L D : ℝ), 1 ≤ L → (∀ i, u i ≤ D) →
            (L ≤ R^(1-ρ) ∨ (0 ≤ D ∧ ∀ i, u i ≤ (1-ρ)*D)) →
            ξ.real (window P y (fun i => L*R^(-elapsed order width i))) ≤
              B*R^(-(∑ i, width i*u i))*L^D := by
  obtain ⟨H,B,a,hH,hB,ha,hg⟩ := h
  refine ⟨H,max B 1,a,hH,by positivity,ha,?_⟩
  filter_upwards [hg,eventually_gt_atTop (1:ℝ)] with R hgood hR
  have hpos := zero_lt_one.trans hR
  intro P hP
  obtain ⟨ξ,hξ,hl,hcap⟩ := hgood P hP
  refine ⟨ξ,hξ,hl,?_⟩
  intro order width hw hsum y L D hL hu hvalid
  let δ := Real.logb R L
  have hδ : 0 ≤ δ := Real.logb_nonneg hR hL
  have he : R^δ = L := Real.rpow_logb hpos hR.ne' (zero_lt_one.trans_le hL)
  let r := fun i => L*R^(-elapsed order width i)
  have hprice : max B 1*R^(-(∑ i, width i*u i))*L^D =
      max B 1*R^(-(∑ i, width i*u i)+δ*D) := by
    rw [Real.rpow_add hpos,Real.rpow_mul hpos.le,he,mul_assoc]
  rw [hprice]
  by_cases hd : δ ≤ 1-ρ
  · obtain ⟨g,hg₀,hg₁,hg',hcut⟩ := cut_prefix order width hw hsum hδ
      (hd.trans (sub_le_self _ hρ))
    let w := fun i => width i-g i
    have hw' : ∀ i, 0 ≤ w i := fun i => sub_nonneg.mpr (hg₁ i)
    have hs : (∑ i, w i) = 1-δ := by
      rw [show (∑ i, w i) = ∑ i, (width i-g i) from rfl,
        Finset.sum_sub_distrib,hsum,hg']
    have hr (i : I) (hi : 0 < w i) : r i ≤ R^(-elapsed order w i) := by
      have ht : elapsed order w i = elapsed order width i - δ := by
        rw [← hcut i (sub_pos.mp hi)]
        unfold elapsed
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : order j ≤ order i <;> simp [w,hj]
      unfold r
      rw [ht,neg_sub,sub_eq_add_neg,Real.rpow_add hpos,he]
    have hp : -(∑ i, w i*u i) ≤ -(∑ i, width i*u i)+δ*D := by
      have hcost : (∑ i, g i*u i) ≤ δ*D := by
        rw [← hg',Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hg₀ i)
      simp only [w,sub_mul,Finset.sum_sub_distrib]
      linarith
    have hmain := hcap order w hw' (by linarith) (by linarith) y r hr
    exact hmain.trans (mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow_of_exponent_le hR.le hp)
      (Real.rpow_nonneg hpos.le _) (hB.le.trans (le_max_left ..)))
  · have hlarge : 0 ≤ D ∧ ∀ i, u i ≤ (1-ρ)*D := hvalid.resolve_left fun h =>
      hd ((Real.logb_le_iff_le_rpow hR (zero_lt_one.trans_le hL)).mpr h)
    have htotal : (∑ i, width i*u i) ≤ δ*D := by
      calc
        _ ≤ ∑ i, width i*((1-ρ)*D) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlarge.2 i) (hw i)
        _ = (1-ρ)*D := by rw [← Finset.sum_mul,hsum,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (lt_of_not_ge hd).le hlarge.1
    have hm : ξ.real (window P y r) ≤ 1 := by
      have hle := (hξ (window P y r)).trans prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    refine hm.trans (one_le_mul_of_one_le_of_one_le (le_max_right ..) ?_)
    exact Real.one_le_rpow hR.le (by linarith)

end ProductFibres.Layers
