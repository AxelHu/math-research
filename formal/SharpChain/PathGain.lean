import SharpChain.PathBoundary

noncomputable section

namespace SharpChain

namespace Path

/-- A segment carries its outgoing edge. The first three values are free,
which lets a first-zero split leave its remaining tail unchanged. -/
def gain (p : ℝ) (h x : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | n+1, i, u, v, w =>
    reward p (h i) u - link (h i) (h (i+1)) u v +
      gain p h x n (i+1) v w (x (i+3))

variable (p : ℝ) (h x : ℕ → ℝ)

def block (n i : ℕ) (u v w z : ℝ) : ℝ :=
  reward p (h i) u - link (h i) (h (i+1)) u v +
    (reward p (h (i+1)) v - link (h (i+1)) (h (i+2)) v w +
      (reward p (h (i+2)) w - link (h (i+2)) (h (i+3)) w z +
        (reward p (h (i+3)) z - link (h (i+3)) (h (i+4)) z (x (i+4)) +
          gain p h x n (i+4) (x (i+4)) (x (i+5)) (x (i+6)))))

theorem block_eq (n i : ℕ) (u v w z : ℝ) :
    block p h x n i u v w z =
      four p (h i) (h (i+1)) (h (i+2)) (h (i+3))
          (2 * coupling (h (i+3)) (h (i+4)) * x (i+4)) u v w z +
        gain p h x n (i+4) (x (i+4)) (x (i+5)) (x (i+6)) := by
  unfold block four three two link
  ring

theorem expand_four (n i : ℕ) (u v w : ℝ) :
    gain p h x (n+4) i u v w = block p h x n i u v w (x (i+3)) := by
  simp only [gain, block]

/-- Quantified over the three free entries, with the sequence x providing
all later entries. -/
def Bounded (n : ℕ) : Prop :=
  ∀ (i : ℕ) (u v w : ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ w →
    gain p h x n i u v w ≤ capacity n * p^2

variable {p h x}

theorem block_bound (hh : ∀ i, h i ^ 2 ≤ 7/50) (hx : ∀ i, 0 ≤ x i)
    {n : ℕ} (ih : ∀ j < n+4, Bounded p h x j)
    (i : ℕ) {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (he : u = 0 ∨ v = 0 ∨ w = 0 ∨ z = 0) :
    block p h x n i u v w z ≤ capacity (n+4) * p^2 := by
  rcases he with rfl | rfl | rfl | rfl
  · rw [block, reward_zero, link_zero_left, sub_zero, zero_add]
    have hl := ih (n+3) (by omega) (i+1) v w z hv hw hz
    simp only [gain] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (cap_mono _) (sq_nonneg _))
  · simp only [block, link_zero_right, link_zero_left, reward_zero, sub_zero, zero_add]
    have hl := ih (n+2) (by omega) (i+2) w z (x (i+4)) hw hz (hx _)
    simp only [gain] at hl
    rw [show n+4 = n+2+2 from rfl, cap_two, add_mul, one_mul, add_comm (capacity _ * p^2)]
    exact add_le_add (single_bound _ _ _) hl
  · simp only [block, link_zero_right, link_zero_left, reward_zero, sub_zero, zero_add]
    have hl := ih (n+1) (by omega) (i+3) z (x (i+4)) (x (i+5)) hz (hx _) (hx _)
    simp only [gain] at hl
    rw [← add_assoc]
    refine (add_le_add (pair_bound p (h i) (h (i+1)) u v) hl).trans ?_
    rw [← add_mul, add_comm]
    exact mul_le_mul_of_nonneg_right (cap_three (n+1)) (sq_nonneg p)
  · simp only [block, link_zero_right, link_zero_left, reward_zero, sub_zero, zero_add]
    have hl := ih n (by omega) (i+4) (x (i+4)) (x (i+5)) (x (i+6)) (hx _) (hx _) (hx _)
    have ht := triple_bound p (hh i) (hh (i+1)) (hh (i+2)) hu hv hw
    unfold three two at ht
    rw [show n+4 = n+2+2 from rfl, cap_two, cap_two]
    linarith only [ht, hl]

theorem gain_step (hh : ∀ i, h i ^ 2 ≤ 7/50) (hx : ∀ i, 0 ≤ x i)
    {n : ℕ} (ih : ∀ j < n+4, Bounded p h x j) : Bounded p h x (n+4) := by
  intro i u v w hu hv hw
  let e := 2 * coupling (h (i+3)) (h (i+4)) * x (i+4)
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hz, hstep⟩ :=
    descend (p := p) (e := e) (hh i) (hh (i+1)) (hh (i+2)) (hh (i+3))
      hu hv hw (hx (i+3))
  apply le_trans _ (block_bound hh hx ih i ha hb hc hd hz)
  rw [expand_four, block_eq, block_eq]
  exact add_le_add hstep le_rfl

end Path

end SharpChain
