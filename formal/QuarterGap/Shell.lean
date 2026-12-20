import QuarterGap.Collision

/-! The adaptive schedule uses two different bounds on the high cells.
At early levels it needs only mass one. At late levels it uses the
number of cells and the bucketwise bound on their probabilities. -/

noncomputable section

namespace QuarterGap

open Finset Real

def target (r : ℝ) (k t : ℕ) := bits k - (1-r) * bits t

def loss (e : ℝ) (k : ℕ) := 3*e + log 2 + log (k+1)

theorem loss_nonneg {e : ℝ} (he : 0 ≤ e) (k : ℕ) : 0 ≤ loss e k := by
  have h := log_nonneg (show 1 ≤ (k : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg k))
  unfold loss
  linarith [logTwo]

theorem shell_cost {r e w n : ℝ} (hr : r ≤ 1) (he : 0 ≤ e)
    (k t i : ℕ) (hc : n ≤ exp (e + bits k - bits i))
    (hw : w ≤ exp (e - r * bits (min i t)))
    (hu : w ≤ exp (e - r * bits (min i t)) * (n * exp (bits t + log 2 - bits k))) :
    exp (e + bits i - bits k) * w ≤ exp (3*e + log 2 - target r k t) := by
  rcases le_total i t with hi|hi
  · apply (mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans
    rw [min_eq_left hi, ← exp_add, exp_le_exp,target]
    linarith [mul_le_mul_of_nonneg_left (bits_mono hi) (sub_nonneg.mpr hr), logTwo]
  · have h' := hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (exp_pos _).le) (exp_pos _).le)
    apply (mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans
    rw [min_eq_right hi, ← exp_add,← exp_add,← exp_add, exp_le_exp,target]
    exact le_of_eq (by ring)

variable {A B I J : Type*} [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]

/-- The local hypotheses are imposed separately at each possible
shell. The conditional low bound is per high cell. -/
structure Shells (P : Law A) (M : Law B) (X : A → I) (Z : B → A → J)
    (k : ℕ) (r e : ℝ) (a : A) where
  level : A → ℕ
  bound : ∀ b, level b ≤ k
  transverse : ∀ i ≤ k, ∀ b ∈ candidates (P.bucket X k) Z a level i,
    hit M (P.bucket X k) Z a b ≤ exp (e + bits i - bits k)
  count : ∀ i ≤ k,
    (((candidates (P.bucket X k) Z a level i).image X).card : ℝ) ≤ exp (e + bits k - bits i)
  localMass : ∀ i ≤ k, ∀ b, P.bucket X k b = P.bucket X k a →
    P.weight (univ.filter fun x => X x = X b ∧ level x = i) ≤
      exp (e - r * bits (min i (P.bucket X k a))) * P.mass X (X b)

theorem Shells.collision {P : Law A} {M : Law B} {X : A → I} {Z : B → A → J}
    {k : ℕ} {r e : ℝ} {a : A} (h : Shells P M X Z k r e a)
    (hr : r ≤ 1) (he : 0 ≤ e) :
    coincidence P M (P.bucket X k) Z a ≤ exp (loss e k - target r k (P.bucket X k a)) := by
  let t := P.bucket X k a
  let u := fun i => exp (e + bits i - bits k)
  let v := exp (3*e + log 2 - target r k t)
  have hv (i : ℕ) (hi : i ≤ k) :
      u i * P.weight (candidates (P.bucket X k) Z a h.level i) ≤ v := by
    let s := candidates (P.bucket X k) Z a h.level i
    have hB (b) (hb : b ∈ s) : P.bucket X k b = t :=
      (mem_filter.mp hb).2.2.1
    have hC (b) (hb : b ∈ s) :
        P.weight (s.filter fun x => X x = X b) ≤
          exp (e-r * bits (min i t)) * P.mass X (X b) := by
      refine (P.weight_mono ?_).trans (h.localMass i hi b (hB b hb))
      intro x hx
      obtain ⟨hx',heq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,heq,(mem_filter.mp hx').2.1⟩
    obtain ⟨h₁,h₂⟩ := P.shell_cells X k t s hB (exp_pos _).le hC
    exact shell_cost hr he k t i (h.count i hi) h₁ h₂
  apply (collision_sum P M (P.bucket X k) Z a h.level k h.bound h.transverse hv).trans
  unfold loss
  rw [show 3*e + log 2 + log (k+1 : ℝ) - target r k t =
    log (k+1 : ℝ) + (3*e + log 2 - target r k t) by ring,
    exp_add,exp_log (by positivity)]

end QuarterGap
