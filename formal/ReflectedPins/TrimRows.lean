import ReflectedPins.Sample

/-! Clipping the incoming and spatial arrays, and recovering all retained reflection rows. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


theorem cap_diff (x y z : ℝ) : |min x z - min y z| ≤ |x-y| := by
  have ha := le_abs_self (x-y)
  have hb := neg_le_abs (x-y)
  rcases le_total x z with hx|hx <;> rcases le_total y z with hy|hy <;>
    simp only [min_eq_left hx,min_eq_left hy,min_eq_right hx,min_eq_right hy] <;>
    first | exact le_rfl | (apply abs_le.mpr; constructor <;> linarith only [hx,hy,ha,hb])

namespace Sample

variable {n p : ℕ} {q s t E : ℝ} (P : Sample n p q s t E)

theorem capped_input (j : ℕ) (hj : j ≤ n) :
    q*j ≤ (∑ i ∈ range j, P.capped i)+2*E := by
  have ht : (∑ i ∈ range j, max (P.α i-p) 0) ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hj)
      (fun _ _ _ => le_max_right _ _)).trans P.incoming_clip
  have hs : (∑ i ∈ range j, P.α i) ≤
      (∑ i ∈ range j, (P.capped i + max (P.α i-p) 0)) := by
    apply sum_le_sum
    intro i _
    unfold capped
    rcases le_total (P.α i) (p:ℝ) with hi|hi
    · rw [min_eq_left hi]
      exact le_add_of_nonneg_right (le_max_right _ _)
    · rw [min_eq_right hi]
      linarith only [le_max_left (P.α i-p) 0]
  rw [sum_add_distrib] at hs
  linarith only [hs,ht,P.prefix_bound j hj]

theorem capped_variation :
    (∑ i ∈ range n, |P.capped (i+1)-P.capped i|) ≤ E :=
  (sum_le_sum fun _ _ => cap_diff _ _ _).trans P.variation

theorem capped_row {u : ℕ} (hu : u ∈ P.live) :
    (∑ k ∈ range u, max (P.capped k-P.free (2*u-k)) 0) ≤ 2*E := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  rw [←sum_range_add_sum_Ico _ (P.start u ha),sum_range_one]
  have hh : (∑ k ∈ Ico 1 u, max (P.capped k-P.free (2*u-k)) 0) ≤ P.toll u := by
    apply sum_le_sum
    intro k _
    apply max_le_max_right
    unfold free capped
    linarith only [min_le_left (P.α k) (p:ℝ)]
  have hc : max (P.capped 0-P.free (2*u-0)) 0 ≤ E := by
    have hf : 0 ≤ P.free (2*u-0) := sub_nonneg.mpr (Nat.cast_le.mpr (P.affine _))
    exact max_le (by unfold capped; linarith only [P.size,hf,min_le_right (P.α 0) (p:ℝ)]) P.pos.le
  linarith only [hh,hb,hc]

def rows : Rows n p q (5*E) where
  S := P.live
  x := P.used
  α := P.capped
  cap := P.free
  start := fun u h => P.start u (mem_filter.mp h).1
  stop := fun u h => P.stop u (mem_filter.mp h).1
  size := by linarith only [P.size,Nat.cast_nonneg (α:=ℝ) p]
  qpos := P.lower
  qle := P.upper
  start_zero := by simp [used]
  active_zero := by
    intro i h
    have h₁ := (P.trim_bounds i).2.2
    rw [P.zero_rank i (mem_filter.mp h).1,Nat.cast_zero] at h₁
    exact le_antisymm h₁ (P.trim_pos i)
  spatial := P.trim_pos
  joint := fun i => (P.trim_bounds i).2.1
  ceiling := fun i => min_le_right _ _
  nonneg := fun i => sub_nonneg.mpr (Nat.cast_le.mpr (P.affine i))
  rank := fun i => by unfold free; linarith only [(P.trim_bounds i).2.2]
  input := fun j hj => by linarith only [P.capped_input j hj,P.pos]
  variation := by linarith only [P.capped_variation,P.pos]
  row := fun _ h => by linarith only [P.capped_row h,P.pos]

theorem integral : P.rows.Integral :=
  fun i => ⟨p-P.rank i,(Nat.cast_sub (P.affine i)).symm⟩

end Sample

end ReflectedPins
