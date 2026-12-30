module

public import PriceWeyr.Dual
public import PriceWeyr.Errors

/-!
# Columns and visibility

For a label q of degree δ(q), a single block of exponent j+1 has ones
on the first j+1 entries in that column. An arbitrary array of heights is
admissible here if it is nonnegative and antitone down each column.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

variable {Q M : Type*} [AddCommMonoid M]

def weights (δ : Q → ℕ) (i : Q × ℕ) : ℕ := δ i.1

def lengths (δ : Q → ℕ) (i : Q × ℕ) : ℕ := (i.2 + 1) * δ i.1

def column (q : Q) (j : ℕ) : (Q × ℕ) →₀ ℤ :=
  ∑ k ∈ Finset.range (j+1), Finsupp.single (q,k) 1

/-- No uniqueness of a block decomposition is required. -/
structure Columns (w : M →+ ((Q × ℕ) →₀ ℤ)) : Prop where
  realize (q : Q) (j : ℕ) : ∃ x, w x = column q j
  nonneg (x : M) (i : Q × ℕ) : 0 ≤ w x i
  antitone (x : M) (q : Q) : Antitone fun j => w x (q,j)

variable {w : M →+ ((Q × ℕ) →₀ ℤ)} {δ : Q → ℕ}

theorem Columns.span (c : Columns w) (i : Q × ℕ) :
    ∃ x y, w x - w y = Finsupp.single i 1 := by
  obtain ⟨q,j⟩ := i
  obtain ⟨x,hx⟩ := c.realize q j
  cases j with
  | zero => exact ⟨x, 0, by simp [hx, column]⟩
  | succ j =>
    obtain ⟨y,hy⟩ := c.realize q j
    refine ⟨x, y, ?_⟩
    rw [hx, hy, column, Finset.sum_range_succ, column, add_sub_cancel_left]

theorem weights_unbounded (hδ : Unbounded δ) : Unbounded (weights δ) := by
  intro r
  obtain ⟨q,hq⟩ := hδ r
  exact ⟨(q,0), hq⟩

theorem Columns.single (c : Columns w) (hδ : Unbounded δ) (r : ℝ) :
    ∃ i x, r < (weights δ i : ℝ) ∧ w x = Finsupp.single i 1 := by
  obtain ⟨q,hq⟩ := hδ r
  obtain ⟨x,hx⟩ := c.realize q 0
  exact ⟨(q,0), x, hq, by simpa [column] using hx⟩

theorem weights_abundant [Nonempty Q] (hδ : ∀ q, 0 < δ q) : Abundant (weights δ) :=
  abundant_of_positive fun i => hδ i.1

theorem column_unit (q : Q) (j : ℕ) (i : Q × ℕ) : |(column q j i : ℝ)| ≤ 1 := by
  classical
  obtain ⟨r,k⟩ := i
  rw [column, sum_apply]
  by_cases he : q = r
  · subst r
    by_cases hk : k < j+1 <;> simp [Finsupp.single_apply, Finset.sum_ite_eq, hk]
  · simp [he]

theorem column_size (q : Q) (j : ℕ) (δ : Q → ℕ) :
    pair (degree (weights δ)) (column q j) = ((j : ℝ) + 1) * (δ q : ℝ) := by
  simp [column, map_sum, degree, weights]

/-- The degree need not grow: arbitrarily long blocks for one label suffice. -/
theorem Columns.large (c : Columns w) (q : Q) (hδ : 0 < δ q) (r : ℝ) :
    ∃ x, r < pair (degree (weights δ)) (w x) ∧ ∀ i, |(w x i : ℝ)| ≤ 1 := by
  obtain ⟨j,hj⟩ := exists_nat_gt r
  obtain ⟨x,hx⟩ := c.realize q j
  refine ⟨x, ?_, hx.symm ▸ column_unit q j⟩
  rw [hx, column_size]
  have hq : (1 : ℝ) ≤ δ q := by exact_mod_cast (show 1 ≤ δ q from hδ)
  exact (hj.trans (lt_add_one _)).trans_le (le_mul_of_one_le_right (by positivity) hq)

/-- Every earlier entry has at least the current height. -/
theorem Columns.cap (c : Columns w) (δ : Q → ℕ) (x : M) (i : Q × ℕ) :
    (w x i : ℝ) * (lengths δ i : ℝ) ≤ pair (degree (weights δ)) (w x) := by
  classical
  obtain ⟨q,j⟩ := i
  have hp (i : Q × ℕ) : 0 ≤ (w x i : ℝ) * degree (weights δ) i :=
    mul_nonneg (by exact_mod_cast c.nonneg x i) (Nat.cast_nonneg _)
  rw [pair_eq_sum]
  rcases (c.nonneg x (q,j)).eq_or_lt with hz|ht
  · rw [← hz, Int.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun i _ => hp i
  have heights (k : ℕ) (hk : k ∈ Finset.range (j+1)) : w x (q,j) ≤ w x (q,k) :=
    c.antitone x q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hs : ∑ _k ∈ Finset.range (j+1), (w x (q,j) : ℝ) * (δ q : ℝ) ≤
      ∑ i ∈ (w x).support, (w x i : ℝ) * degree (weights δ) i := by
    apply Finset.sum_le_sum_of_injOn (fun k => (q,k))
    · exact fun _ _ _ _ he => (Prod.mk.inj he).2
    · intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact Finsupp.mem_support_iff.mpr (ht.trans_le (heights k hk)).ne'
    · intro k hk
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast heights k hk) (Nat.cast_nonneg _)
    · exact fun i _ _ => hp i
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  unfold lengths
  rw [Nat.cast_mul, mul_left_comm]
  exact hs

theorem Columns.observations (c : Columns w) (hδ : ∀ q, 0 < δ q)
    (obs : ℕ → M → M → Prop)
    (same : ∀ {h x y}, obs h x y →
      pair (degree (weights δ)) (w x) = pair (degree (weights δ)) (w y))
    (visible : ∀ {h x y}, obs h x y →
      ∀ i, 2 * lengths δ i ≤ h → w x i = w y i) :
    Observations w (weights δ) (lengths δ) obs :=
  ⟨fun i => Nat.mul_pos (Nat.succ_pos _) (hδ i.1), c.nonneg, c.cap δ, same, visible⟩

/-- The unweighted cumulative counts suffice. The degree factor in
kernel dimensions is canceled using its positivity. -/
def cumulative (z : (Q × ℕ) →₀ ℤ) (q : Q) (j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range j, z (q,k)

theorem visible_of_counts {z z' : (Q × ℕ) →₀ ℤ} {h : ℕ}
    (hδ : ∀ q, 0 < δ q)
    (counts : ∀ q j, 2 * (j * δ q) ≤ h →
      (δ q : ℤ) * cumulative z q j = (δ q : ℤ) * cumulative z' q j)
    (i : Q × ℕ) (hi : 2 * lengths δ i ≤ h) : z i = z' i := by
  obtain ⟨q,j⟩ := i
  have hp : (δ q : ℤ) ≠ 0 := by exact_mod_cast (hδ q).ne'
  have hprev : 2 * (j * δ q) ≤ h :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ j))) hi
  have h1 := mul_left_cancel₀ hp (counts q j hprev)
  have h2 := mul_left_cancel₀ hp (counts q (j+1) hi)
  rw [cumulative, Finset.sum_range_succ, cumulative, Finset.sum_range_succ] at h2
  unfold cumulative at h1
  rw [h1] at h2
  exact add_left_cancel h2

end PhasePrices.Weyr
