import ReflectedPins.ZetaWindow

/-! The complete available prefix at a marked row, including an odd terminal length. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

theorem full_row (hb : b ∈ R.S)
    (hj : j < b) (hm : R.markers b j = 1) :
    (∑ k ∈ range (b-j), max (R.α k-R.c b (j+k)) 0) ≤ 2*E := by
  let u := b-j/2
  let d := j%2
  have hu : u ∈ R.S := by
    by_contra hf
    have hh : R.markers b j = 0 := if_neg hf
    linarith only [hm,hh]
  have hs : (∑ k ∈ range (b-j), R.defect u (d+k)) ≤ E := by
    apply le_trans _ (R.cost_prefix hu le_rfl)
    apply inject_sum (fun k => d+k) (R.defect u) (fun _ _ => le_max_right _ _)
    · intro k hk
      have := mem_range.mp hk
      apply mem_range.mpr
      unfold u d
      omega
    · exact fun _ _ _ _ he => Nat.add_left_cancel he
  have ht : (∑ k ∈ range (b-j), |R.α (k+1)-R.α k|) ≤ E :=
    (sum_le_sum_of_subset_of_nonneg
      (range_mono (show b-j ≤ n by have := R.stop b hb; omega))
      (fun _ _ _ => abs_nonneg _)).trans R.variation
  have hw (k : ℕ) : max (R.α k-R.c b (j+k)) 0 ≤
      R.defect u (d+k)+|R.α (k+1)-R.α k| := by
    have hh : R.α k-R.α (d+k) ≤ |R.α (k+1)-R.α k| := by
      rcases (show d=0 ∨ d=1 by unfold d;omega) with hd|hd
      · rw [hd,zero_add,sub_self]
        exact abs_nonneg _
      · rw [hd,add_comm]
        linarith only [neg_le_abs (R.α (k+1)-R.α k)]
    have he : R.c u (d+k)=R.c b (j+k) := by
      unfold c u d
      rw [show 2*(b-j/2)-(j%2+k)=2*b-(j+k) by omega]
    unfold defect
    rw [he]
    exact max_le (by linarith only [hh,le_max_left (R.α (d+k)-R.c b (j+k)) 0])
      (add_nonneg (le_max_right _ _) (abs_nonneg _))
  have hv := sum_le_sum (s:=range (b-j)) (fun k _ => hw k)
  rw [sum_add_distrib] at hv
  linarith only [hs,ht,hv]

def horizon (hi : R.Integral) (hb : b ∈ R.S) : Band (b) p q E where
  P := R.markers b
  α := R.α
  c := R.c b
  start := by simp [markers,flag,hb]
  binary := R.marked _
  unit := fun j => ⟨(R.spatial j).trans (R.joint j),R.ceiling j⟩
  cost := fun j => ⟨R.nonneg _,by unfold c; linarith only [R.spatial (2*b-j),R.rank (2*b-j)]⟩
  integral := fun j => hi (2*b-j)
  size := R.size
  pos := R.qpos
  floor := fun j hj => R.input j (by have := R.stop b hb;omega)
  change := (sum_le_sum_of_subset_of_nonneg
    (range_mono (show b ≤ n by have := R.stop b hb; omega))
    (fun _ _ _ => abs_nonneg _)).trans R.variation
  row := fun _ hj hm => R.full_row hb hj hm

end Rows

end ReflectedPins
