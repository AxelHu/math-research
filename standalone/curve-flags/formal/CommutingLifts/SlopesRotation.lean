module
public import CommutingLifts.CyclicRotation
public import Mathlib.Order.Iterate

/-!
# Rotation bounds at the first excluded step of a periodic refinement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Slopes

open Function Cyclic

/-- A lower bound that survives deletion of empty colors. -/
theorem floor_bound {h c : ℤ → ℤ} {b : ℤ}
    (step : ∀ i, c i + b ≤ c (h i)) (i : ℤ) (m : ℕ) :
    c i + m * b ≤ c ((h^[m]) i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (add_le_add_left ih _).trans (step _)

/-- A synchronous weak refinement strictly increases the rotation of
the first excluded step, allowing empty colors and repeated spaces. -/
theorem rotation_rise {h c : ℤ → ℤ} {p l i t : ℤ} {k m q : ℕ}
    (hm : 0 < m) (hq : 0 < q)
    (per : ∀ j, c (j + l) = c j + (m : ℤ) * k)
    (step : ∀ j, c j + (m : ℤ) * p < c (h j + 1))
    (cycle : ((fun j => h j + 1)^[q]) i = i + t * l) :
    p * q < t * k := by
  have b := floor_bound (h := fun j => h j + 1) (c := c) (b := (m : ℤ) * p + 1)
    (fun j => by have := step j; omega) i q
  rw [cycle, period_turns per] at b
  have mq : (0 : ℤ) < m := by exact_mod_cast hm
  have pq : (0 : ℤ) < q := by exact_mod_cast hq
  apply lt_of_mul_lt_mul_left _ mq.le
  linarith

lemma per_iterate {h : ℤ → ℤ} {l : ℤ} (per : ∀ i, h (i + l) = h i + l)
    (n : ℕ) (i : ℤ) : (h^[n]) (i + l) = (h^[n]) i + l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, per, iterate_succ_apply']


lemma repeat_upper {h : ℤ → ℤ} {l p i : ℤ} {k : ℕ}
    (per : ∀ j, h (j + l) = h j + l) (mono : Monotone h)
    (hb : (h^[k]) i ≤ i + p * l) (q : ℕ) :
    (h^[k * q]) i ≤ i + p * q * l := by
  rw [iterate_mul]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply']
    apply ((mono.iterate k) ih).trans
    rw [period_turns (per_iterate per k), Nat.cast_succ]
    linarith

lemma repeat_cycle {h : ℤ → ℤ} {l t a : ℤ} {q : ℕ}
    (per : ∀ j, h (j + l) = h j + l) (cycle : (h^[q]) a = a + t * l) (k : ℕ) :
    (h^[q * k]) a = a + t * k * l := by
  rw [iterate_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, period_turns (per_iterate per q), cycle, Nat.cast_succ]
    ring

/-- An orbit of larger rotation forces advance after k steps from every
starting point. One common multiple suffices, without an asymptotic limit. -/
theorem advance {h : ℤ → ℤ} {l t a p : ℤ} {q k : ℕ} (hl : 0 < l)
    (per : ∀ j, h (j + l) = h j + l) (mono : Monotone h)
    (cycle : (h^[q]) a = a + t * l) (gap : p * q < t * k) (i : ℤ) :
    i + p * l < (h^[k]) i := by
  by_contra! hb
  let u := (i - a) / l
  have hem : u * l + (i - a) % l = i - a := by
    rw [mul_comm u]
    exact Int.mul_ediv_add_emod _ _
  have hm := Int.emod_nonneg (i - a) hl.ne'
  have ht := Int.emod_lt_of_pos (i - a) hl
  have below : a + u * l ≤ i := by omega
  have above : i < a + u * l + l := by omega
  have bound := ((mono.iterate (k * q)) below).trans (repeat_upper per mono hb q)
  rw [period_turns (per_iterate per (k * q)), Nat.mul_comm k q,
      repeat_cycle per cycle] at bound
  have jump := mul_le_mul_of_nonneg_right (show p * q + 1 ≤ t * k by omega) hl.le
  linarith only [above, bound, jump]


lemma iter_adj {f g : ℤ → ℤ} (adj : ∀ x y, f x ≤ y ↔ x ≤ g y) (n : ℕ) (x y : ℤ) :
    (f^[n]) x ≤ y ↔ x ≤ (g^[n]) y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply' f, adj, ih, iterate_succ_apply g]

/-- The right adjoint to the first excluded step gives exactly the opposite
pair of half-open coarse bounds in the reverse recursion. -/
theorem adj_interval {h g : ℤ → ℤ} (adj : ∀ x y, h x + 1 ≤ y ↔ x ≤ g y)
    {a b c d i : ℤ} (ha : g a = c) (hb : g b = d) (lo : c < i) (hi : i ≤ d) :
    a ≤ h i ∧ h i < b := by
  have ml := (adj i a).not.mpr (by omega)
  have mh := (adj i b).mpr (by omega)
  omega


/-- Rotation data for the reverse recursion. The upper bound of one
gives a natural-valued rank after negating the numerator. -/
structure ReverseRotation (n : ℕ) where
  p : ℤ
  k : ℕ
  pos : 0 < k
  bound : k ≤ n
  upper : p ≤ k

namespace ReverseRotation

def opposed {n : ℕ} (u : ReverseRotation n) : Rotation n 1 1 :=
  ⟨-u.p, u.k, u.pos, u.bound, by have := u.upper; simp; omega⟩

theorem wellFounded (n : ℕ) :
    WellFounded (fun u v : ReverseRotation n => v.p * u.k < u.p * v.k) := by
  apply (measure (fun u : ReverseRotation n => u.opposed.level.toNat)).wf.mono
  intro u v h
  apply Rotation.level_lt (by decide : 0 < 1)
  simp only [Rotation.lowerThan, opposed, neg_mul]
  exact neg_lt_neg h

end ReverseRotation

end Slopes

end
end CommutingLifts
