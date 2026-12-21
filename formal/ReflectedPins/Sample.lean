import ReflectedPins.Gamma

/-! Sampled path inequalities before clipping and removal of exceptional reflection centres. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def flag (s : Finset ℕ) (i : ℕ) : ℝ := if i ∈ s then 1 else 0

/-- The error E measures first-order terms, whereas the total reflected
error has budget E². All arrays can be extended by zero after the last
position. The terminal value is kept explicit when shifting endpoints. -/
structure Sample (n p : ℕ) (q s t E : ℝ) where
  active : Finset ℕ
  rank : ℕ → ℕ
  x : ℕ → ℝ
  α : ℕ → ℝ
  joint : ℕ → ℝ
  size : (p:ℝ)+3 ≤ E
  lower : 0 ≤ q
  upper : q ≤ p
  start : ∀ u ∈ active, 1 ≤ u
  stop : ∀ u ∈ active, 2*u ≤ n
  affine : ∀ i, rank i ≤ p
  zero_rank : ∀ u ∈ active, rank u = 0
  spatial_nn : ∀ i, 0 ≤ x i
  incoming_nn : ∀ i, 0 ≤ α i
  joint_nn : ∀ i, 0 ≤ joint i
  joint_upper : ∀ i, joint i ≤ (p:ℝ)+3
  source : (s-1)*n ≤ (∑ i ∈ range n, x i)+E
  pins : t*n ≤ (∑ i ∈ range n, joint i)+E
  prefix_bound : ∀ j ≤ n, q*j ≤ (∑ i ∈ range j, α i)+E
  suffix_bound : ∀ j ≤ n, q*((n:ℝ)-j) ≤ (∑ i ∈ Ico j n, joint i)+E
  incoming_clip : (∑ i ∈ range n, max (α i-p) 0) ≤ E
  variation : (∑ i ∈ range n, |α (i+1)-α i|) ≤ E
  excess : (∑ i ∈ range n, (max (x i-α i) 0 + max (x i-rank i) 0)) ≤ E
  budget : (∑ i ∈ range n, max (x i+joint i-p-2*flag active i) 0) ≤ E
  reflections : (∑ u ∈ active, ∑ k ∈ Ico 1 u,
    max (α k+rank (2*u-k)-p) 0) ≤ E^2

namespace Sample

variable {n p : ℕ} {q s t E : ℝ} (P : Sample n p q s t E)

def toll (u : ℕ) := ∑ k ∈ Ico 1 u, max (P.α k+P.rank (2*u-k)-p) 0
def rejected := P.active.filter fun u => E < P.toll u
def live := P.active.filter fun u => P.toll u ≤ E
def capped (i : ℕ) := min (P.α i) (p:ℝ)
def used (i : ℕ) := if i = 0 then 0 else min (P.x i) (min (P.α i) (P.rank i))
def free (i : ℕ) := (p:ℝ)-P.rank i

include P in
theorem pos : 0 < E := by linarith only [P.size,Nat.cast_nonneg (α:=ℝ) p]

theorem reject_count : (P.rejected.card:ℝ) ≤ E := by
  have hh : (∑ _ ∈ P.rejected, E) ≤ E^2 := by
    apply le_trans _ P.reflections
    apply le_trans _ (show (∑ u ∈ P.rejected, P.toll u) ≤ ∑ u ∈ P.active, P.toll u from
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sum_nonneg fun _ _ => le_max_right _ _))
    exact sum_le_sum fun _ hu => (mem_filter.mp hu).2.le
  rw [sum_const,nsmul_eq_mul,sq] at hh
  exact le_of_mul_le_mul_right hh P.pos

theorem retain (i : ℕ) : flag P.active i = flag P.live i+flag P.rejected i := by
  by_cases h : i ∈ P.active
  · rcases le_or_gt (P.toll i) E with he|he
    · simp [flag,live,rejected,h,he,not_lt.mpr he]
    · simp [flag,live,rejected,h,he,not_le.mpr he]
  · simp [flag,live,rejected,h]

theorem trim_pos (i : ℕ) : 0 ≤ P.used i := by
  unfold used
  split
  · exact le_rfl
  · exact le_min (P.spatial_nn i) (le_min (P.incoming_nn i) (Nat.cast_nonneg _))

theorem trim_bounds (i : ℕ) :
    P.used i ≤ P.x i ∧ P.used i ≤ P.capped i ∧ P.used i ≤ (P.rank i:ℝ) := by
  have hw : (P.rank i:ℝ) ≤ p := Nat.cast_le.mpr (P.affine i)
  unfold used capped
  split
  · exact ⟨P.spatial_nn i,le_min (P.incoming_nn i) (Nat.cast_nonneg _),Nat.cast_nonneg _⟩
  · exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_min le_rfl hw), (min_le_right _ _).trans (min_le_right _ _)⟩

end Sample

end ReflectedPins
