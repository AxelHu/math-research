import CutOverlaps.HistoryScanOscillation

/-! Count high contrasts while excluding the first few
mesh errors. The count works in both dimensions. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

def levels (u v t : ℕ) (η : ℝ) :=
  (Finset.range v).filter fun k => t ≤ k ∧ η ≤ oscillation q p (u+v) k

theorem level_count (u v t : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (D*v - (pointPrice q p (u+v) - pointPrice q p u)) * Real.log 2 - 10 ≤
      2*(v*η + t + (levels q p u v t η).card) := by
  let T := levels q p u v t η
  let earlySet := Finset.range v ∩ Finset.range t
  have cost (S : Finset ℕ) (hS : S ⊆ Finset.range v) :
      (∑ k ∈ Finset.range v, if k ∈ S then (1:ℝ) else 0) = S.card := by
    rw [← Finset.sum_filter]
    have eq : (Finset.range v).filter (· ∈ S) = S := by
      ext k
      exact Finset.mem_filter.trans ⟨And.right,fun hk => ⟨hS hk,hk⟩⟩
    simp [eq]
  have cap : ∑ k ∈ Finset.range v, oscillation q p (u+v) k ≤
      ∑ k ∈ Finset.range v, (η+(if k ∈ earlySet then (1:ℝ) else 0)+(if k ∈ T then (1:ℝ) else 0)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h : oscillation q p (u+v) k ≤ 1 := oscillation_le q p _ _
    by_cases early : k < t
    · rw [if_pos (show k ∈ earlySet from Finset.mem_inter.mpr ⟨hk,Finset.mem_range.mpr early⟩)]
      split <;> linarith
    rw [if_neg (show k ∉ earlySet from fun h => early (Finset.mem_range.mp (Finset.mem_inter.mp h).2))]
    by_cases good : η ≤ oscillation q p (u+v) k
    · rw [if_pos (show k ∈ T from Finset.mem_filter.mpr ⟨hk,not_lt.mp early,good⟩)]
      linarith
    split <;> linarith
  have le : D ∈ Icc (0:ℝ) 2 := by
    rcases p.shape with h | h <;> rw [h.1] <;> constructor <;> norm_num
  refine (telescope q p u v).trans ((mul_le_mul_of_nonneg_left cap le.1).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,cost earlySet Finset.inter_subset_left,
    cost T (Finset.filter_subset _ _),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have ht : earlySet.card ≤ t :=
    (Finset.card_le_card (show earlySet ⊆ Finset.range t from Finset.inter_subset_right)).trans_eq
      (Finset.card_range _)
  exact mul_le_mul le.2 (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr ht)) le_rfl) (by positivity) (by norm_num)



end CutOverlaps.History.Sets.Scan
