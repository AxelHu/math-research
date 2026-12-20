import SharpChain.SeparatorTotal

/-! Local edits may improve a near-minimal path by at most 1/1600. -/

noncomputable section
namespace SharpChain.Separation

variable {d i j : ℕ} {h x : ℕ → ℝ}

theorem Near.edit (H : Near d h x) {y : ℕ → ℝ} (_hij : i ≤ j) (hj : j ≤ d)
    (hy : ∀ k, 0 ≤ y k) (hl : ∀ k, k ≤ i → y k = x k) (hr : ∀ k, j ≤ k → y k = x k) :
    total h x j - total h x i ≤ total h y j - total h y i + 1/1600 := by
  have h0 := (hl 0 (Nat.zero_le _)).trans H.left
  have he := (hr d hj).trans H.right
  have hymin := total_ge H.span H.odd H.cap hy h0 he
  have initial : total h y i = total h x i := by
    apply Finset.sum_congr rfl
    intro t ht
    have := Finset.mem_range.mp ht
    rw [hl t (by omega), hl (t+1) (by omega)]
  have later (n) (hn : j ≤ n) :
      total h y n - total h x n = total h y j - total h x j := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [total_succ h y n, total_succ h x n, hr n hn, hr (n+1) (by omega)]
      linarith only [ih]
  linarith only [initial, later d hj, hymin, H.close]

def arc (h x : ℕ → ℝ) (i : ℕ) (u v w t : ℝ) : ℝ :=
  step (h i) (h (i+1)) (x i) u +
  step (h (i+1)) (h (i+2)) u v +
  step (h (i+2)) (h (i+3)) v w +
  step (h (i+3)) (h (i+4)) w t +
  step (h (i+4)) (h (i+5)) t (x (i+5))

theorem Near.edit_four (H : Near d h x) (hi : i+5 ≤ d)
    (u v w t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    arc h x i (x (i+1)) (x (i+2)) (x (i+3)) (x (i+4)) ≤ arc h x i u v w t+1/1600 := by
  let y := fun j => if j = i+1 then u else if j = i+2 then v else
                    if j = i+3 then w else if j = i+4 then t else x j
  have hy (j) : 0 ≤ y j := by
    unfold y
    split_ifs <;> first | assumption | exact H.pos _
  have hl (j) (hj : j ≤ i) : y j = x j := by
    unfold y
    split_ifs <;> first | omega | rfl
  have hr (j) (hj : i+5 ≤ j) : y j = x j := by
    unfold y
    split_ifs <;> first | omega | rfl
  have he := H.edit (show i ≤ i+5 by omega) hi hy hl hr
  simp only [total_succ] at he
  rw [hl i le_rfl, hr (i+5) le_rfl] at he
  have e1 : y (i+1) = u := by simp [y]
  have e2 : y (i+2) = v := by simp [y]
  have e3 : y (i+3) = w := by simp [y]
  have e4 : y (i+4) = t := by simp [y]
  rw [e1,e2,e3,e4] at he
  unfold arc
  linarith only [he]

def arcThree (h x : ℕ → ℝ) (i : ℕ) (u v w : ℝ) : ℝ :=
  step (h i) (h (i+1)) (x i) u +
  step (h (i+1)) (h (i+2)) u v +
  step (h (i+2)) (h (i+3)) v w +
  step (h (i+3)) (h (i+4)) w (x (i+4))

theorem Near.edit_three (H : Near d h x) (hi : i+4 ≤ d)
    (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    arcThree h x i (x (i+1)) (x (i+2)) (x (i+3)) ≤ arcThree h x i u v w+1/1600 := by
  let y := fun j => if j = i+1 then u else if j = i+2 then v else
                    if j = i+3 then w else x j
  have hy (j) : 0 ≤ y j := by
    unfold y
    split_ifs <;> first | assumption | exact H.pos _
  have hl (j) (hj : j ≤ i) : y j = x j := by
    unfold y
    split_ifs <;> first | omega | rfl
  have hr (j) (hj : i+4 ≤ j) : y j = x j := by
    unfold y
    split_ifs <;> first | omega | rfl
  have he := H.edit (show i ≤ i+4 by omega) hi hy hl hr
  simp only [total_succ] at he
  rw [hl i le_rfl, hr (i+4) le_rfl] at he
  have e1 : y (i+1) = u := by simp [y]
  have e2 : y (i+2) = v := by simp [y]
  have e3 : y (i+3) = w := by simp [y]
  rw [e1,e2,e3] at he
  unfold arcThree
  linarith only [he]

end SharpChain.Separation
