module

public import PriceWeyr.Domination

/-!
# From finite tests to the resolution criterion

The matrix-specific inputs are separated here. They are the dimensions
of primary kernels as weighted cumulative heights, visibility of the
counts of length r at 2r+1 copies, the converse sufficiency of counts
through length r at r+1 copies, and two labels of each required degree.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

variable {Q M : Type*} [AddCommMonoid M]

/-- A size, together with all primary kernel counts of length at most r,
is the information compared here. -/
def agree (δ : Q → ℕ) (r : ℕ) (z z' : (Q × ℕ) →₀ ℤ) : Prop :=
  pair (degree (weights δ)) z = pair (degree (weights δ)) z' ∧
    ∀ q j, j * δ q ≤ r →
      (δ q : ℤ) * cumulative z q j = (δ q : ℤ) * cumulative z' q j

/-- At h+1 copies, agreement determines all counts through floor(h/2),
and is guaranteed by all counts through h. -/
structure Tests (w : M →+ ((Q × ℕ) →₀ ℤ)) (δ : Q → ℕ)
    (obs : ℕ → M → M → Prop) : Prop extends Columns w where
  positive (q : Q) : 0 < δ q
  labels (k : ℕ) : ∃ q q', q ≠ q' ∧ δ q = Dyadic.deg k ∧ δ q' = Dyadic.deg k
  necessary {h : ℕ} {x y : M} : obs h x y → agree δ (h / 2) (w x) (w y)
  sufficient {h : ℕ} {x y : M} : agree δ h (w x) (w y) → obs h x y

variable {w : M →+ ((Q × ℕ) →₀ ℤ)} {δ : Q → ℕ} {obs : ℕ → M → M → Prop}

theorem Tests.observations (t : Tests w δ obs) :
    Observations w (weights δ) (lengths δ) obs := by
  refine t.toColumns.observations t.positive obs (fun hxy => (t.necessary hxy).1) ?_
  intro h x y hxy
  apply visible_of_counts t.positive
  intro q j hj
  exact (t.necessary hxy).2 q j (by omega)

private theorem cumulative_zero {q q' : Q} {j h : ℕ} (hj : j * δ q ≤ h)
    (hq : h < δ q') : cumulative (Finsupp.single (q',0) 1) q j = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k hk
  have hne : (q',0) ≠ (q,k) := by
    intro he
    obtain ⟨rfl,_⟩ := Prod.mk.inj he
    have h1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.zero_le k |>.trans_lt (Finset.mem_range.mp hk))
    have hle := Nat.mul_le_mul_right (δ q') h1
    omega
  simp [hne]

theorem Tests.blind (t : Tests w δ obs) : BlindPairs w (weights δ) obs := by
  intro k
  obtain ⟨q,q',hne,hq,hq'⟩ := t.labels k
  obtain ⟨x,hx⟩ := t.realize q 0
  obtain ⟨y,hy⟩ := t.realize q' 0
  simp [column] at hx hy
  refine ⟨(q,0), (q',0), x, y, fun he => hne (Prod.mk.inj he).1, hq, hq', hx, hy, ?_⟩
  intro h hh
  apply t.sufficient
  rw [hx,hy]
  constructor
  · simp [degree, weights, hq, hq']
  · intro r j hj
    rw [cumulative_zero (q' := q) hj (hq.symm ▸ hh), cumulative_zero (q' := q') hj (hq'.symm ▸ hh)]

theorem Tests.unbounded (t : Tests w δ obs) : Unbounded δ := by
  intro r
  obtain ⟨i,hi⟩ := t.blind.unbounded r
  exact ⟨i.1, hi⟩

/-- Equality through the largest possible count length determines the
whole array. This gives a finite cutoff independent of the price. -/
theorem Observations.exact (o : Observations w (weights δ) (lengths δ) obs)
    {h : ℕ} {x y : M} (hxy : obs h x y)
    (large : 2 * pair (degree (weights δ)) (w x) ≤ (h : ℝ)) : w x = w y := by
  have vanishes (z : M) (hz : 2 * pair (degree (weights δ)) (w z) ≤ (h : ℝ))
      (i : Q × ℕ) (hi : h < 2 * lengths δ i) : w z i = 0 := by
    by_contra hne
    have hp : (1 : ℝ) ≤ w z i := by
      exact_mod_cast (show (1 : ℤ) ≤ w z i from Int.add_one_le_of_lt
        (lt_of_le_of_ne (o.nonneg z i) (Ne.symm hne)))
    have hl : (lengths δ i : ℝ) ≤ pair (degree (weights δ)) (w z) := by
      exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hp).trans (o.cap z i)
    have hi' : (h : ℝ) < 2 * (lengths δ i : ℝ) := by exact_mod_cast hi
    linarith
  ext i
  rcases le_or_gt (2 * lengths δ i) h with hi|hi
  · exact o.visible hxy i hi
  · rw [vanishes x large i hi, vanishes y (o.same hxy ▸ large) i hi]

theorem Tests.exact (t : Tests w δ obs) {h : ℕ} {x y : M} (hxy : obs h x y)
    (large : 2 * pair (degree (weights δ)) (w x) ≤ (h : ℝ)) : w x = w y :=
  t.observations.exact hxy large

end PhasePrices.Weyr
