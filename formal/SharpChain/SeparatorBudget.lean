import SharpChain.SeparatorTriple

/-! Lower bounds on a suffix of either parity, starting at a small
entry. The endpoint term changes sign on an odd suffix. -/

noncomputable section
namespace SharpChain.Separation

def allowance (n : ℕ) (z : ℝ) : ℝ :=
  if n%2 = 0 then 16/25*z else tax - 16/25*z

def excess (d : ℕ) (h x : ℕ → ℝ) (i : ℕ) : ℝ :=
  trail d h x i - allowance (d-i) (x i)

private theorem odd_cost {n m : ℕ} {z t : ℝ} (hp : n%2 + m%2 = 1)
    (hz : z ≤ small) (ht : t ≤ small) :
    allowance n z ≤ tax - 16/25*(z+t) + allowance m t ∧
    (n%2 = 0 → allowance n z + 1/1600 < tax - 16/25*(z+t) + allowance m t) := by
  unfold allowance tax
  unfold small at hz ht
  by_cases hn : n%2 = 0
  · rw [if_pos hn, if_neg (by omega : ¬ m%2 = 0)]
    exact ⟨by linarith only [hz,ht],fun _ => by linarith only [hz,ht]⟩
  rw [if_neg hn, if_pos (by omega : m%2 = 0)]
  exact ⟨by linarith,fun he => (hn he).elim⟩

private theorem even_cost {n m : ℕ} {z t : ℝ} (hp : n%2 = m%2)
    (hz : 0 ≤ z) (ht : 0 ≤ t) :
    allowance n z ≤ 16/25*(z+t) + allowance m t := by
  unfold allowance
  rw [hp]
  split <;> linarith only [hz, ht]

variable {d i : ℕ} {h x : ℕ → ℝ}

theorem single_nonneg (h x : ℝ) : 0 ≤ singlePenalty h x :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)

theorem double_nonneg (x : ℝ) : 0 ≤ doublePenalty x :=
  mul_nonneg (by norm_num) (sq_nonneg _)

theorem Near.one (H : Near d h x) (hi : i+1 ≤ d)
    (hs : x i ≤ small) (ht : x (i+1) ≤ small) :
    1/1600 + excess d h x (i+1) < excess d h x i := by
  have h1 := step_unit (H.pos i) (H.pos (i+1)) hs ht (H.cap i) (H.cap (i+1))
  have h2 := (odd_cost (n := d-i) (m := d-(i+1)) (by omega) hs ht).1
  unfold excess
  linarith only [h1,h2,trail_succ d h x i]

theorem Near.two (H : Near d h x) (hi : i+2 ≤ d)
    (hs : x i ≤ small) (ht : x (i+2) ≤ small) :
    singlePenalty (h (i+1)) (x (i+1)) + excess d h x (i+2) ≤ excess d h x i := by
  have h1 := step_single (h := h (i+1)) (x := x (i+1))
    (H.pos i) (H.pos (i+2)) hs ht (H.cap i) (H.cap (i+2))
  have h2 := even_cost (n := d-i) (m := d-(i+2)) (by omega) (H.pos i) (H.pos (i+2))
  unfold excess
  linarith only [h1,h2,trail_succ d h x i,trail_succ d h x (i+1)]

theorem Near.three (H : Near d h x) (hi : i+3 ≤ d)
    (hs : x i ≤ small) (ht : x (i+3) ≤ small) :
    doublePenalty (x (i+1)) + doublePenalty (x (i+2)) + excess d h x (i+3) ≤
        excess d h x i ∧
    ((d-i)%2 = 0 → 1/1600 + excess d h x (i+3) < excess d h x i) := by
  have h1 := step_double (H.pos (i+1)) (H.pos (i+2)) (H.pos i) (H.pos (i+3)) hs ht
    (H.cap i) (H.cap (i+1)) (H.cap (i+2)) (H.cap (i+3))
  have h2 := odd_cost (n := d-i) (m := d-(i+3)) (by omega) hs ht
  have h3 := trail_succ d h x i
  have h4 := trail_succ d h x (i+1)
  have h5 := trail_succ d h x (i+2)
  unfold excess
  refine ⟨by linarith only [h1,h2.1,h3,h4,h5],fun he => ?_⟩
  linarith only [h1,h2.2 he,h3,h4,h5,double_nonneg (x (i+1)),double_nonneg (x (i+2))]

theorem Near.next_small (H : Near d h x) (hi : i < d) :
    x (i+1) ≤ small ∨ (i+2 ≤ d ∧ x (i+2) ≤ small) ∨
      (i+3 ≤ d ∧ x (i+3) ≤ small) := by
  have he : x d ≤ small := by rw [H.right]; norm_num [small]
  by_cases h1 : x (i+1) ≤ small
  · exact Or.inl h1
  have hd1 : i+1 ≠ d := fun h => h1 (h.symm ▸ he)
  by_cases h2 : x (i+2) ≤ small
  · exact Or.inr (Or.inl ⟨by omega,h2⟩)
  have hd2 : i+2 ≠ d := fun h => h2 (h.symm ▸ he)
  refine Or.inr (Or.inr ⟨by omega, ?_⟩)
  by_contra! h3
  have hd3 : i+3 ≠ d := fun h => h3.not_ge (h.symm ▸ he)
  exact H.no_three (by omega) (lt_of_not_ge h1) (lt_of_not_ge h2) h3

end SharpChain.Separation
