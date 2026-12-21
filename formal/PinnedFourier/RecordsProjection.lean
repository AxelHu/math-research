import PinnedFourier.RecordsTree

/-! The four-direction estimate. The number of children above each
four-tuple of projected bins is the only inverse-image hypothesis. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

structure Quad (V : Type*) where
  first : V
  second : V
  third : V
  fourth : V

namespace Tree
variable {α V β : Type*} (T : Tree α V β) [DecidableEq α] [DecidableEq β]

def common (q : Quad V) (a : α) (i j l m : β) : Finset α :=
  ((((T.kids a).filter fun b => T.bin q.first a b = i).filter
    fun b => T.bin q.second a b = j).filter fun b => T.bin q.third a b = l).filter
    fun b => T.bin q.fourth a b = m

def InverseBound (q : Quad V) (K : ℝ) (a : α) : Prop :=
  ∀ i j l m, ((T.common q a i j l m).card : ℝ) ≤ K

/-- The inverse bound is required only at reachable, nonterminal levels. -/
def Thin (q : Quad V) (K : ℝ) : ℕ → α → Prop
  | 0, _ => True
  | k+1, a => T.InverseBound q K a ∧ ∀ b ∈ T.kids a, Thin q K k b

omit [DecidableEq α] in
theorem thin_of_all {q : Quad V} {K : ℝ} (h : ∀ b, T.InverseBound q K b)
    (k : ℕ) (a : α) : T.Thin q K k a := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih => exact ⟨h a, fun b _ => ih b⟩

def fourStep (q : Quad V) (k : ℕ) (a b : α) : ℝ :=
  T.prob q.first k a (T.bin q.first a b) *
  (T.prob q.second k a (T.bin q.second a b) *
  (T.prob q.third k a (T.bin q.third a b) *
  T.prob q.fourth k a (T.bin q.fourth a b)))

def fourScore (q : Quad V) (k : ℕ) (a x : α) : ℝ :=
  T.score q.first k a x * T.score q.second k a x *
  T.score q.third k a x * T.score q.fourth k a x

theorem avg_bin_le (ht : T.Separated) (v : V) (k : ℕ) {a : α}
    {s : Finset α} (hs : s ⊆ T.kids a) (f : α → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ i : β, ∑ b ∈ s with T.bin v a b = i, f b ≤ K) :
    ∑ b ∈ s, T.prob v k a (T.bin v a b) * f b ≤ K := by
  have hm : ∀ b ∈ s, T.bin v a b ∈ (T.kids a).image (T.bin v a) :=
    fun b hb => mem_image_of_mem _ (hs hb)
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ (T.kids a).image (T.bin v a), T.prob v k a j * K := by
      refine sum_le_sum (fun j _ => ?_)
      apply le_trans _ (mul_le_mul_of_nonneg_left (hf j) (T.prob_nonneg v k a j))
      rw [mul_sum]
      exact sum_le_sum fun b hb => by rw [(mem_filter.mp hb).2]
    _ ≤ K := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hk (T.prob_sum_le ht v k a)

theorem fourStep_sum (ht : T.Separated) {q : Quad V} {K : ℝ} {a : α}
    (hk : 0 ≤ K) (hb : T.InverseBound q K a) (k : ℕ) :
    ∑ b ∈ T.kids a, T.fourStep q k a b ≤ K := by
  unfold fourStep
  apply T.avg_bin_le ht q.first k (Subset.refl _) _ hk
  intro i
  apply T.avg_bin_le ht q.second k (filter_subset _ _) _ hk
  intro j
  apply T.avg_bin_le ht q.third k ((filter_subset _ _).trans (filter_subset _ _)) _ hk
  intro l
  let s := (((T.kids a).filter fun b => T.bin q.first a b = i).filter
    fun b => T.bin q.second a b = j).filter fun b => T.bin q.third a b = l
  have hs : s ⊆ T.kids a := (filter_subset _ _).trans
    ((filter_subset _ _).trans (filter_subset _ _))
  simpa only [mul_one] using
    T.avg_bin_le ht q.fourth k hs (fun _ => 1) hk (fun m => by
      simpa only [sum_const,nsmul_eq_mul,mul_one] using hb i j l m)

theorem fourScore_pos (ht : T.Separated) (q : Quad V) {k : ℕ} {a x : α}
    (hx : x ∈ T.leaves k a) : 0 < T.fourScore q k a x :=
  mul_pos (mul_pos (mul_pos (T.score_pos ht _ hx) (T.score_pos ht _ hx))
    (T.score_pos ht _ hx)) (T.score_pos ht _ hx)

theorem fourScore_sum (ht : T.Separated) {q : Quad V} {K : ℝ} {k : ℕ} {a : α}
    (hk : 0 ≤ K) (hb : T.Thin q K k a) :
    ∑ x ∈ T.leaves k a, T.fourScore q k a x ≤ K ^ k := by
  induction k generalizing a with
  | zero => simp [leaves,fourScore,score]
  | succ k ih =>
    obtain ⟨hi, hkids⟩ := hb
    rw [T.sum_leaves ht]
    calc
      _ ≤ ∑ b ∈ T.kids a, T.fourStep q k a b * K ^ k := by
        refine sum_le_sum (fun b hb => ?_)
        have hstep : 0 ≤ T.fourStep q k a b :=
          mul_nonneg (T.prob_nonneg _ _ _ _) (mul_nonneg (T.prob_nonneg _ _ _ _)
            (mul_nonneg (T.prob_nonneg _ _ _ _) (T.prob_nonneg _ _ _ _)))
        apply le_trans _ (mul_le_mul_of_nonneg_left (ih (hkids b hb)) hstep)
        rw [mul_sum]
        refine le_of_eq (sum_congr rfl fun x hx => ?_)
        simp only [fourScore,T.score_step ht _ hb hx,fourStep]
        ring
      _ ≤ K ^ (k+1) := by
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right (T.fourStep_sum ht hk hi k) (pow_nonneg hk _)

end Tree
end PinnedFourier.Records
