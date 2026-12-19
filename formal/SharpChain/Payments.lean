import SharpChain.CountCut

noncomputable section

namespace SharpChain

open scoped Classical

variable {α : Type*} {V : Finset α} {r : α → ℕ} {w : α → ℝ} {L : Mesh}

theorem charge_sum (h : ∀ x ∈ V, w x ∈ L.points) (hw : ∀ x, 0 ≤ w x)
    (s : α → ℝ) (hs : ∀ x, 0 ≤ s x) (r : α → ℕ) (i : ℕ) :
    L.total (fun a => L.total (fun b => charged V r w i s a b)) ≤
      ∑ x ∈ level V r i, w x * s x := by
  simp only [charged, L.sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [L.tensor, L.indicator (h x (mem_level.mp hx).1)]
  exact mul_le_mul_of_nonneg_left (L.indicator_le (hs x)) (hw x)

theorem peak_positive (hw : ∀ x, 0 ≤ w x) (s : Finset α) :
    0 ≤ peak w s := by
  unfold peak
  split
  · exact hw _
  · exact le_rfl

variable [PartialOrder α] {K : Finset α} (W : ∀ x ∈ V, Window K x)

theorem up_sum (h : ∀ x ∈ V, w x ∈ L.points) (hw : ∀ x, 0 ≤ w x)
    (r : α → ℕ) (i : ℕ) :
    L.total (fun a => L.total (fun b => charged V r w i (upValue W r w) a b)) ≤
      upMass V r w W i := by
  have hs : ∀ x, 0 ≤ upValue W r w x := by
    intro x
    unfold upValue
    split
    · exact peak_positive hw _
    · exact le_rfl
  refine (charge_sum h hw _ hs r i).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x hx
  rw [upTerm_on (mem_level.mp hx).1, upValue, dif_pos (mem_level.mp hx).1]

theorem down_sum (h : ∀ x ∈ V, w x ∈ L.points) (hw : ∀ x, 0 ≤ w x)
    (r : α → ℕ) (i : ℕ) :
    L.total (fun a => L.total (fun b => charged V r w i (downValue W r w) b a)) ≤
      downMass V r w W i := by
  have hs : ∀ x, 0 ≤ downValue W r w x := by
    intro x
    unfold downValue
    split
    · exact peak_positive hw _
    · exact le_rfl
  rw [L.swap]
  refine (charge_sum h hw _ hs r i).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x hx
  rw [downTerm_on (mem_level.mp hx).1, downValue, dif_pos (mem_level.mp hx).1]

theorem pair_sum (h : ∀ x ∈ V, w x ∈ L.points) (hr : RectRank r) (i : ℕ) :
    L.total (fun a => L.total (fun b => pairCut V r w i a b)) = adjacent V r w i := by
  simp only [pairCut, L.sum, adjacent, crossMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hv, hi⟩ := mem_level.mp hx
  obtain ⟨hu, hj⟩ := mem_level.mp hy
  have hny : ¬ y ≤ x := by
    intro hle
    have h' := hr.strict.monotone hle
    omega
  simp only [L.scaleRight (cell (¬ x < y)), L.tensor, L.indicator (h x hv),
    L.indicator (h y hu)]
  by_cases he : x ≤ y
  · have hlt : x < y := lt_of_le_not_ge he hny
    simp [cell, hlt, he]
  · simp [cell, he, hny, show ¬ x < y from fun h' => he h'.le]

theorem adjacent_estimate (h : ∀ x ∈ V, w x ∈ L.points) (hw : ∀ x, 0 ≤ w x)
    (hK : LinearSet K) (hr : RectRank r) (i : ℕ) :
    (89/100 - height L (cut V r w i) * height L (cut V r w (i+1))) *
      levelMass V r w i * levelMass V r w (i+1) ≤
      adjacent V r w i + upMass V r w W i + downMass V r w W (i+1) := by
  let n := cut V r w i
  let m := cut V r w (i+1)
  have e : L.total (fun a => L.total (fun b =>
        89/100 * n a * m b - kernel (n a) (m b))) ≤
      L.total (fun a => L.total (fun b => pairCut V r w i a b +
        (charged V r w i (upValue W r w) a b + charged V r w (i+1) (downValue W r w) b a))) :=
    L.mono fun a _ => L.mono fun b _ => cut_estimate W hK hr i a b w
  simp only [L.add, L.sub, pair_sum h hr] at e
  have hs : L.total (fun a => L.total (fun b => 89/100 * n a * m b)) =
      89/100 * area L n * area L m := by
    rw [L.tensor, L.scale]
    rfl
  rw [hs] at e
  have hc := overlap_cauchy L n m
  unfold overlap at hc
  rw [← height_times L n, ← height_times L m] at hc
  rw [← area_eq h r i, ← area_eq h r (i+1)]
  change (89/100 - height L n * height L m) * area L n * area L m ≤ _
  linarith only [e, hc, up_sum W h hw r i, down_sum W h hw r (i+1)]

end SharpChain
