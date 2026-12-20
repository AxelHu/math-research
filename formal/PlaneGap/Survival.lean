import PlaneGap.Proxy
import PlaneGap.Deviation

/-! A single surviving sublaw with bounds for all targets simultaneously.
The denominator for each target remains the original coarse-cell mass. -/

noncomputable section

namespace PlaneGap

open Finset Real

variable {A U D : Type*} [Fintype A] [DecidableEq U] (P : Law A)
  (b : A → U) (T : D → A → Bool) (S : A → ℝ)

theorem discard (K L τ κ : ℝ) (hL : 0 < L)
    (hs : (∑ x with S x ≤ K, P.p x) ≤ τ)
    (bad : Finset U) (hb : (∑ u ∈ bad, parent P b u) ≤ κ)
    (ht : ∀ u ∉ bad, ∀ t, surviving P b T S K u t ≤ L * parent P b u / exp K) :
    ∃ good : Finset A, (∑ x ∈ good, P.p x) ≥ 1 - τ - κ ∧
      ∀ u t, (∑ x ∈ good with b x = u ∧ T t x = true, P.p x) ≤
        L * parent P b u / exp K := by
  classical
  let low := univ.filter fun x => S x ≤ K
  let lost := univ.filter fun x => b x ∈ bad
  let good := (low ∪ lost)ᶜ
  have e (x : A) : x ∈ good ↔ K < S x ∧ b x ∉ bad := by simp [good,low,lost]
  refine ⟨good,?_,?_⟩
  · have hmap : ∀ x ∈ lost, b x ∈ bad := fun x hx => (mem_filter.mp hx).2
    have hc : ∑ x ∈ lost, P.p x ≤ κ := by
      rw [← sum_fiberwise_of_maps_to hmap]
      apply le_trans _ hb
      apply sum_le_sum
      intro u _
      exact sum_le_sum_of_subset_of_nonneg (fun x hx =>
        mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2⟩) (fun x _ _ => P.nonneg x)
    have hsum : (∑ x ∈ low ∪ lost, P.p x) + ∑ x ∈ good, P.p x = 1 := by
      rw [← sum_union (disjoint_compl_right (a := low ∪ lost))]
      have hc' (s : Finset A) : s ∪ sᶜ = univ := by ext x; simp
      rw [hc',P.total]
    have hu : (∑ x ∈ low ∪ lost, P.p x) + (∑ x ∈ low ∩ lost, P.p x) ≤ τ + κ := by
      rw [sum_union_inter]
      exact add_le_add hs hc
    have hv : 0 ≤ ∑ x ∈ low ∩ lost, P.p x := sum_nonneg (fun x _ => P.nonneg x)
    linarith
  · intro u t
    by_cases h : u ∈ bad
    · have he : (good.filter fun x => b x = u ∧ T t x = true) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hg,hu,_⟩ := mem_filter.mp hx
        exact ((e x).mp hg).2 (hu.symm ▸ h)
      rw [he,sum_empty]
      have hp : 0 ≤ parent P b u := sum_nonneg fun x _ => P.nonneg x
      exact div_nonneg (mul_nonneg hL.le hp) (exp_pos _).le
    · apply le_trans _ (ht u h t)
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨hg,hu,he⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_univ _,hu,he,((e x).mp hg).1.le⟩
      · exact fun x _ _ => P.nonneg x

end PlaneGap
