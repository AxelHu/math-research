import ConditionalPowers.WindowCell
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace ConditionalPowers.WindowLayer
open TubeGridLabels WindowCell AffineTubeGrid
abbrev Key (b : ℕ) := Fin b → ℤ

structure Layer (b : ℕ) where
  keys : Finset (Key b)
  w : Key b → ℝ≥0∞
  law : Key b → Measure (E b)

def weight {b : ℕ} (a : Layer b) : ℝ≥0∞ := ∑ k ∈ a.keys, a.w k
def total {b : ℕ} (a : Layer b) : Measure (E b) := ∑ k ∈ a.keys, a.w k • a.law k
def valid {b : ℕ} (a : Layer b) (d : ℕ) (M α : ℝ) : Prop :=
  ∀ k ∈ a.keys, 0 < a.w k ∧ a.law k univ ≤ 1 ∧ a.law k (cell M⁻¹ k)ᶜ = 0 ∧
    ∀ A : Plane b d, a.law k (tube A.1 (M^2)⁻¹) ≤ ENNReal.ofReal (M^(-α))

private theorem restrict_union_sum {X J : Type*} [MeasurableSpace X]
    (μ : Measure X) (I : Finset J) (B : J → Set X) (hdis : (I : Set J).PairwiseDisjoint B)
    (hm : ∀ j, MeasurableSet (B j)) :
    μ.restrict (⋃ j ∈ I, B j) = ∑ j ∈ I, μ.restrict (B j) := by
  rw [Measure.restrict_biUnion_finset hdis hm]
  exact Measure.sum_coe_finset I (fun i => μ.restrict (B i))

theorem step {b d : ℕ} (μ : Measure (E b)) [IsProbabilityMeasure μ]
    (M α : ℝ) (hM : 1 ≤ M) (B : Set (E b)) (hm : MeasurableSet B)
    (I : Finset (Key b)) (hI : ∀ x ∈ B, tag M⁻¹ x ∈ I) :
    ∃ (a : Layer b) (D : Set (E b)) (J : Finset (Key b)),
      valid a d M α ∧ weight a ≤ 1 ∧ MeasurableSet D ∧ D ⊆ B ∧
      μ.restrict B = total a + μ.restrict D ∧ (∀ x ∈ D, tag (M^2)⁻¹ x ∈ J) ∧
      (J.card:ℝ) ≤ (I.card:ℝ) * (gridFactor b d * M^((d:ℝ)+α)) := by
  classical
  let S := fun k : Key b => B ∩ cell M⁻¹ k
  have hS (k) : MeasurableSet (S k) := hm.inter (measurable_cell _ _)
  have hsub (k) : S k ⊆ cell M⁻¹ k := inter_subset_right
  choose G F hG hGS hcap hcov hn using fun k => extract_cell (d:=d) μ M α hM k (S k) (hS k) (hsub k)
  let H := fun k => S k \ G k
  have hH (k) : MeasurableSet (H k) := (hS k).diff (hG k)
  have disj (U : Key b → Set (E b)) (hU : ∀ k, U k ⊆ S k) : (I:Set (Key b)).PairwiseDisjoint U := by
    intro k _ j _ hk
    exact Set.disjoint_left.mpr fun _ hx hy => hk ((hsub _ (hU _ hx)).symm.trans (hsub _ (hU _ hy)))
  have hUnion : (⋃ k ∈ I, S k) = B := by
    ext x
    constructor
    · intro hx; obtain ⟨k,_,hk⟩ := Set.mem_iUnion₂.mp hx; exact hk.1
    · intro hx; exact Set.mem_iUnion₂.mpr ⟨_,hI x hx,hx,rfl⟩
  let P := I.filter fun k => μ (S k) ≠ 0
  let ν := fun k => (μ (S k))⁻¹ • μ.restrict (G k)
  let a : Layer b := ⟨P, fun k => μ (S k), ν⟩
  let D := ⋃ k ∈ I, H k
  refine ⟨a,D,I.biUnion F,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    have hw := (Finset.mem_filter.mp hk).2
    have ht := measure_ne_top μ (S k)
    have hw' := ENNReal.inv_mul_cancel hw ht
    refine ⟨pos_iff_ne_zero.mpr hw, ?_, ?_, ?_⟩
    · change (μ (S k))⁻¹ * μ.restrict (G k) univ ≤ 1
      rw [Measure.restrict_apply_univ,← hw']
      exact mul_le_mul_right (measure_mono (hGS k)) _
    · change (μ (S k))⁻¹ * μ.restrict (G k) (cell M⁻¹ k)ᶜ = 0
      rw [Measure.restrict_apply (measurable_cell _ _).compl]
      have hnull : (cell M⁻¹ k)ᶜ ∩ G k = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
        hx.1 (hsub k (hGS k hx.2))
      simp [hnull]
    · intro A
      change (μ (S k))⁻¹ * μ.restrict (G k) (tube A.1 (M^2)⁻¹) ≤ _
      rw [Measure.restrict_apply (measurable_tube _ _),Set.inter_comm]
      have hh := ENNReal.ofReal_le_ofReal (hcap k A)
      rw [ofReal_measureReal, ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith : 0 ≤ M) _),
        ofReal_measureReal] at hh
      calc
        _ ≤ _ := mul_le_mul_right hh _
        _ = _ := by rw [mul_left_comm,hw',mul_one]
  · change (∑ k ∈ P, μ (S k)) ≤ 1
    calc
      _ ≤ ∑ k ∈ I, μ (S k) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
      _ = μ B := by rw [← hUnion, measure_biUnion_finset (disj S fun _ => Subset.rfl) (fun k _ => hS k)]
      _ ≤ 1 := prob_le_one
  · exact Finset.measurableSet_biUnion _ fun k _ => hH k
  · intro x hx; obtain ⟨k,_,hk⟩ := Set.mem_iUnion₂.mp hx; exact hk.1.1
  · have hsum : total a = ∑ k ∈ I, μ.restrict (G k) := by
      change (∑ k ∈ P, μ (S k) • ((μ (S k))⁻¹ • μ.restrict (G k))) = _
      calc
        _ = ∑ k ∈ P, μ.restrict (G k) := Finset.sum_congr rfl fun k hk => by
          have hw := (Finset.mem_filter.mp hk).2
          rw [← smul_assoc, smul_eq_mul, ENNReal.mul_inv_cancel hw (measure_ne_top μ _),one_smul]
        _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' => by
          have h0 : μ (S k) = 0 := by simpa [P,hk] using hk'
          exact Measure.restrict_eq_zero.mpr (measure_mono_null (hGS k) h0)
    rw [hsum,show μ.restrict D = ∑ k ∈ I, μ.restrict (H k) from
      restrict_union_sum _ _ _ (disj H fun _ => diff_subset) hH,← Finset.sum_add_distrib]
    calc
      _ = ∑ k ∈ I, μ.restrict (S k) := hUnion ▸ restrict_union_sum μ I S (disj S fun _ => Subset.rfl) hS
      _ = _ := Finset.sum_congr rfl fun k _ => by
        have heq : G k ∪ H k = S k := Set.union_diff_cancel (hGS k)
        exact heq ▸ Measure.restrict_union Set.disjoint_sdiff_right (hH k)
  · intro x hx
    obtain ⟨k,hk,hxk⟩ := Set.mem_iUnion₂.mp hx
    exact Finset.mem_biUnion.mpr ⟨k,hk,hcov k x hxk.1 hxk.2⟩
  · have hh : ((I.biUnion F).card:ℝ) ≤ ∑ k ∈ I, ((F k).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s:=I) (t:=F)
    exact hh.trans ((Finset.sum_le_sum fun k _ => hn k).trans_eq (by simp))
end ConditionalPowers.WindowLayer
