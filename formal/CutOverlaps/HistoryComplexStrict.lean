import CutOverlaps.HistoryComplexDecay
import CutOverlaps.HistoryComplexBlocks

/-! Uniform strict contraction on a possibly nonconvex compact set.
For close pairs use the derivative bound on a fixed thickening. For
distant pairs compare with the diameter of the whole word image. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts (Word)
open TestGeometry (product)

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A} {L n : ℕ}

theorem eventual_contraction [Finite A] (family : OpenFamily Δ φ)
    (compact : IsCompact K) (sub : K ⊆ Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : List A, w.length = n →
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        dist (RealMultipliers.word φ w x) (RealMultipliers.word φ w y) < dist x y) ∧
      (∀ x ∈ K, ‖deriv (RealMultipliers.word φ w) x‖ < 1) := by
  obtain ⟨r,hr,room⟩ := compact.exists_cthickening_subset_open family.op sub
  obtain ⟨q,hq,q1,⟨C,_,diameter⟩,derivative⟩ := open_decay family
  obtain ⟨M,_,bound⟩ := derivative _ room compact.cthickening
  have zero := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le q1
  have small := zero.const_mul C
  have slope := zero.const_mul M
  rw [mul_zero] at small slope
  filter_upwards [eventually_gt_atTop 0,small.eventually (gt_mem_nhds hr),
    slope.eventually (gt_mem_nhds zero_lt_one)] with n pos dn sn
  intro w len
  have ne : w ≠ [] := by rintro rfl; simp at len; omega
  subst n
  refine ⟨?_,fun x hx => (bound w x (self_subset_cthickening _ hx)).trans_lt sn⟩
  intro x hx y hy diff
  obtain h | h := le_total (dist x y) r
  · have disk := closedBall_subset_cthickening hx r
    have estimate := (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (family.hol w z (room (disk hz))).differentiableAt)
      (fun z hz => bound w z (disk hz)) (mem_closedBall_self hr.le)
      (mem_closedBall.mpr (by rwa [dist_comm] : dist y x ≤ r))
    rw [dist_comm,dist_comm x y,dist_eq_norm,dist_eq_norm]
    exact estimate.trans_lt (mul_lt_of_lt_one_left (sub_ne_zero.mpr diff.symm |>
      norm_pos_iff.mpr) sn)
  exact (diameter w ne x (sub hx) y (sub hy)).trans_lt (lt_of_lt_of_le dn h)

theorem contracting_blocks [Nonempty A] [Finite A] (family : OpenFamily Δ φ) :
    ∃ K, IsCompact K ∧ IsConnected K ∧ K ⊆ Δ ∧
      (∀ i, closure (φ i '' Δ) ⊆ interior K) ∧
      ∀ᶠ L : ℕ in atTop, ∀ u : Word A L,
        MapsTo (product φ u) K (interior K) ∧
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist (product φ u x) (product φ u y) < dist x y) ∧
        (∀ x ∈ K, ‖deriv (product φ u) x‖ < 1) := by
  obtain ⟨K,compact,conn,sub,hull⟩ := trapping_hull family
  refine ⟨K,compact,conn,sub,hull,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventual_contraction family compact sub] with L pos small
  intro u
  rw [product_word]
  obtain ⟨i,cover⟩ := word_image family (positive_list (u := u) pos)
  exact ⟨fun _ hx => hull i (cover (subset_closure (mem_image_of_mem _ (sub hx)))),
    small _ (List.length_ofFn ..)⟩

end CutOverlaps.History
