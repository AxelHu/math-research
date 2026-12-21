import PinnedFourier.RecordsTree

/-! The inverse product bound. The projection tests only count bins
meeting the selected leaves. The probabilities still use every original
leaf below each parent. -/

open Finset
noncomputable section
namespace PinnedFourier.Records.Tree
variable {α V β : Type*} (T : Tree α V β) [DecidableEq α] [DecidableEq β]

def live (S : Finset α) (k : ℕ) (a : α) : Finset α :=
  (T.kids a).filter fun b => (T.leaves k b ∩ S).Nonempty

def Narrow (v : V) (C : ℝ) (S : Finset α) : ℕ → α → Prop
  | 0, _ => True
  | k+1, a => (((T.live S k a).image (T.bin v a)).card : ℝ) ≤ C ∧
      ∀ b ∈ T.kids a, Narrow v C S k b

theorem per_bin (v : V) (k : ℕ) {a : α} {s : Finset α} (hs : s ⊆ T.kids a) (j : β) :
    ∑ b ∈ s with T.bin v a b = j,
        T.count k b / T.prob v k a (T.bin v a b) ≤ T.count (k+1) a := by
  have hu : ∑ b ∈ s with T.bin v a b = j, T.count k b ≤ T.binCount v k a j :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs) fun _ _ _ => T.count_nonneg _ _
  calc
    _ = (∑ b ∈ s with T.bin v a b = j, T.count k b) / T.prob v k a j := by
      rw [sum_div]
      exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
    _ ≤ T.binCount v k a j / T.prob v k a j :=
      div_le_div_of_nonneg_right hu (T.prob_nonneg _ _ _ _)
    _ ≤ T.count (k+1) a := by
      rw [prob,div_div_eq_mul_div,mul_comm,mul_div_assoc]
      exact mul_le_of_le_one_right (T.count_nonneg _ _) (div_self_le_one _)

theorem per_level (v : V) (k : ℕ) {a : α} {s : Finset α} {C : ℝ}
    (hs : s ⊆ T.kids a) (hn : ((s.image (T.bin v a)).card : ℝ) ≤ C) :
    ∑ b ∈ s, T.count k b / T.prob v k a (T.bin v a b) ≤ T.count (k+1) a * C := by
  have hm : ∀ b ∈ s, T.bin v a b ∈ s.image (T.bin v a) := fun b hb => mem_image_of_mem _ hb
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _j ∈ s.image (T.bin v a), T.count (k+1) a :=
      sum_le_sum fun j _ => T.per_bin v k hs j
    _ ≤ T.count (k+1) a * C := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hn (T.count_nonneg _ _)

theorem inverse_sum (ht : T.Separated) {v : V} {k : ℕ} {a : α} {S : Finset α} {C : ℝ}
    (hc : 0 ≤ C) (hn : T.Narrow v C S k a) :
    ∑ x ∈ T.leaves k a ∩ S, (T.score v k a x)⁻¹ ≤ T.count k a * C^k := by
  induction k generalizing a with
  | zero =>
    by_cases ha : a ∈ S <;> simp [leaves,count,score,ha]
  | succ k ih =>
    obtain ⟨hnum,hkids⟩ := hn
    have hs : T.live S k a ⊆ T.kids a := filter_subset _ _
    rw [T.sum_selected ht,← sum_subset hs (by
      intro b hb hno
      have he : T.leaves k b ∩ S = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun he => hno (mem_filter.mpr ⟨hb,he⟩))
      rw [he,sum_empty])]
    calc
      _ ≤ ∑ b ∈ T.live S k a, T.count k b / T.prob v k a (T.bin v a b) * C ^ k := by
        refine sum_le_sum fun b hb => ?_
        let p := T.prob v k a (T.bin v a b)
        have hp : 0 ≤ p := T.prob_nonneg _ _ _ _
        have he : (∑ x ∈ T.leaves k b ∩ S, (T.score v (k+1) a x)⁻¹) =
            (∑ x ∈ T.leaves k b ∩ S, (T.score v k b x)⁻¹) / p := by
          rw [sum_div]
          refine sum_congr rfl fun x hx => ?_
          rw [T.score_step ht v (hs hb) (mem_inter.mp hx).1,mul_inv_rev,div_eq_mul_inv]
        rw [he]
        apply (div_le_div_of_nonneg_right (ih (hkids b (hs hb))) hp).trans
        exact le_of_eq (mul_div_right_comm _ _ _)
      _ ≤ T.count (k+1) a * C ^ (k+1) := by
        rw [← sum_mul,pow_succ',← mul_assoc]
        exact mul_le_mul_of_nonneg_right (T.per_level v k hs hnum) (pow_nonneg hc _)

theorem tube (ht : T.Separated) {v : V} {k : ℕ} {a : α} {S : Finset α} {C H : ℝ}
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hs : S ⊆ T.leaves k a) (hn : T.Narrow v C S k a)
    (hl : ∀ x ∈ S, T.score v k a x ≤ H) :
    (S.card : ℝ) ≤ T.count k a * C^k * H := by
  have hi := T.inverse_sum ht hc hn
  rw [inter_eq_right.mpr hs] at hi
  apply le_trans _ (mul_le_mul_of_nonneg_right hi hh)
  rw [sum_mul]
  calc
    _ = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have hp := T.score_pos ht v (hs hx)
      exact (inv_mul_cancel₀ hp.ne').ge.trans
        (mul_le_mul_of_nonneg_left (hl x hx) (inv_nonneg.mpr hp.le))

end PinnedFourier.Records.Tree
