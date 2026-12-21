import ReflectedPins.Floor

/-! Cancel the translated deficit on the entire prefix. This avoids repeated charging along separate progressions. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Rows

variable {n b d u k : ℕ} {p q E C r : ℝ} (R : Rows n p q E)

def want (C : ℝ) (i : ℕ) := max (C-R.α i) 0

theorem positive (C : ℝ) (i : ℕ) : 0 ≤ R.want C i := le_max_right _ _

theorem first_part (C : ℝ) (b k : ℕ) :
    R.want C k-R.credit b k ≤ R.penalty C b k := by
  rw [sub_le_iff_le_add]
  unfold want credit penalty
  exact max_le (by
    linarith only [le_max_left (C-R.c b k) 0,
      le_max_left (R.c b k-R.α k) 0])
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem translate (C : ℝ) (hu : u ≤ b) (hd : d = shift b u) (k : ℕ) :
    R.want C (d+k)-R.credit b (d+k) ≤ R.want C k+R.moved b u (d+k) := by
  have hm : R.α k-R.c b (d+k) ≤ R.moved b u (d+k) := by
    rw [moved,if_pos ⟨hu,by omega⟩,show d+k-shift b u = k by omega]
    exact le_max_left _ _
  rw [sub_le_iff_le_add]
  unfold want credit
  exact max_le (by
    linarith only [le_max_left (C-R.α k) 0,hm,
      le_max_left (R.c b (d+k)-R.α (d+k)) 0])
    (add_nonneg (add_nonneg (le_max_right _ _) (R.moved_pos _ _ _)) (le_max_right _ _))

theorem recover (C : ℝ) (hd : d ≤ b)
    (move : d = b ∨ ∃ u ∈ R.S, u ≤ b ∧ d = shift b u) :
    (∑ k ∈ range (b-d), (R.want C (d+k)-R.credit b (d+k))) ≤
      (∑ k ∈ range (b-d), R.want C k)+E := by
  rcases move with rfl|⟨u,hu,hu',he⟩
  · simpa using R.pos.le
  have hh := sum_le_sum (s:=range (b-d)) (fun k _ => R.translate C hu' he k)
  rw [sum_add_distrib] at hh
  apply hh.trans (add_le_add le_rfl _)
  have he' := sum_range_add (R.moved b u) d (b-d)
  rw [Nat.add_sub_of_le hd] at he'
  have hn : 0 ≤ ∑ k ∈ range d, R.moved b u k :=
    sum_nonneg fun k _ => R.moved_pos _ _ k
  linarith only [R.move_cost hu b,he',hn]

theorem cancel (C : ℝ) (hd : d ≤ b)
    (move : d = b ∨ ∃ u ∈ R.S, u ≤ b ∧ d = shift b u) :
    (∑ k ∈ Ico (b-d) b, R.want C k) ≤
      (∑ k ∈ range b, R.credit b k)+(∑ k ∈ range d, R.penalty C b k)+E := by
  have he := sum_range_add (fun k => R.want C k-R.credit b k) d (b-d)
  rw [Nat.add_sub_of_le hd,sum_sub_distrib] at he
  have hf := sum_le_sum (s:=range d) fun k _ => R.first_part C b k
  rw [sum_Ico_eq_sub _ (Nat.sub_le _ _)]
  linarith only [he,hf,R.recover C hd move]

end Rows

end ReflectedPins
