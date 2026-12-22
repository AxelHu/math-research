import CutOverlaps.StepSquare

/-! A positive density of levels with a planar response. Discarding an
arbitrary fixed number of the finest levels costs at most that number
of units in the telescoping bound. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

private theorem charge (L K : ℕ) (η : ℝ) (pos : 0 ≤ η) :
    let T := (Finset.range L).filter (fun k => K ≤ k ∧ η ≤ contrast μ x (2^k))
    (L - Dictionary.price μ x / 2) * Real.log 2 ≤ L*η + K + T.card := by
  intro T
  let D := Finset.range L ∩ Finset.range K
  have sub : D ⊆ Finset.range K := Finset.inter_subset_right
  have sub' : D ⊆ Finset.range L := Finset.inter_subset_left
  have cost (S : Finset ℕ) (hS : S ⊆ Finset.range L) :
      (∑ k ∈ Finset.range L, if k ∈ S then (1:ℝ) else 0) = S.card := by
    rw [← Finset.sum_filter]
    have eq : (Finset.range L).filter (· ∈ S) = S := by
      ext k
      exact Finset.mem_filter.trans ⟨And.right,fun hk => ⟨hS hk,hk⟩⟩
    simp [eq]
  refine (telescope μ x L).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range L, (η + (if k ∈ D then (1:ℝ) else 0) +
          (if k ∈ T then (1:ℝ) else 0)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have cap := contrast_le μ x (d := 2^k) (by positivity)
      by_cases small : k < K
      · rw [if_pos (show k ∈ D from Finset.mem_inter.mpr ⟨hk,Finset.mem_range.mpr small⟩)]
        split <;> linarith
      rw [if_neg (show k ∉ D from fun h =>
        small (Finset.mem_range.mp (Finset.mem_inter.mp h).2))]
      by_cases high : η ≤ contrast μ x (2^k)
      · rw [if_pos (show k ∈ T from Finset.mem_filter.mpr ⟨hk,not_lt.mp small,high⟩)]
        linarith
      split <;> linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, cost D sub',
        cost T (Finset.filter_subset _ _), Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have bound : D.card ≤ K :=
        (Finset.card_le_card sub).trans_eq (Finset.card_range _)
      exact add_le_add_left (add_le_add_right (Nat.cast_le.mpr bound) _) _

theorem detected {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
      [Fintype Y] (μ : Measure Y) [IsProbabilityMeasure μ] (x : Y → GridPoint),
      Dictionary.price μ x ≤ (2-δ)*L →
      ∃ U : Finset ℕ, U ⊆ Finset.range (L+1) ∧
        δ * Real.log 2 / 4 * L ≤ U.card ∧
        ∀ u ∈ U, K ≤ L-u ∧ δ * Real.log 2 / 8 ≤ contrast μ x (2^(L-u)) := by
  let η := δ * Real.log 2 / 8
  have hη : 0 < η := by unfold η; have := log_two_pos; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((K:ℝ)/η)
  filter_upwards [eventually_ge_atTop N] with L hL
  intro Y _ _ _ ν inst v small
  let T := (Finset.range L).filter (fun k => K ≤ k ∧ η ≤ contrast ν v (2^k))
  refine ⟨T.image (fun k => L-k),?_,?_,?_⟩
  · intro u hu
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  · have inj : Set.InjOn (fun k => L-k) (T : Set ℕ) := by
      intro a ha b hb eq
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      change L-a = L-b at eq
      omega
    rw [Finset.card_image_of_injOn inj]
    have gain := charge ν v L K η hη.le
    have hk := (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hL))
    have small' := mul_le_mul_of_nonneg_right small log_two_pos.le
    change (_:ℝ) ≤ _ + (T.card:ℝ) at gain
    unfold η at gain hk
    linarith only [gain,hk,small']
  · intro u hu
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    have h := Finset.mem_filter.mp hk
    rw [Nat.sub_sub_self (Finset.mem_range.mp h.1).le]
    exact h.2

end CutOverlaps.Step.Plane
