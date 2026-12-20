import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A column-sum inequality for a report depending on independent shared data.
The finite type X is the support of the source. Only the masses of the source
itself must be positive, and their minimum does not occur in any estimate.
The report may depend on every part of the source, including information not
contained in the label we are trying to recover. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {X G V Z : Type*} [Fintype X]

/-- Probability of the fiber through the actual sample. -/
def mass (p : X → ℝ) (v : X → V) (x : X) : ℝ :=
  ∑ y ∈ univ.filter (fun y => v y = v x), p y

/-- Shannon entropy of a label in bits, with the sum over actual samples. -/
def entropy (p : X → ℝ) (v : X → V) : ℝ :=
  -(∑ x, p x * log (mass p v x)) / log 2

/-- Mean entropy of a deterministic report conditional on the shared data G. -/
def given [Fintype G] (p : X → ℝ) (q : G → ℝ) (z : G → X → Z) : ℝ :=
  ∑ g, q g * entropy p (z g)

/-- Pairwise collision probability over the random choice of shared data. -/
def collision [Fintype G] (q : G → ℝ) (z : G → X → Z) (x y : X) : ℝ :=
  ∑ g, q g * (if z g y = z g x then (1 : ℝ) else 0)

lemma mass_pos {p : X → ℝ} (hp : ∀ x, 0 < p x) (v : X → V) (x : X) :
    0 < mass p v x :=
  lt_of_lt_of_le (hp x) (single_le_sum (fun y _ => (hp y).le)
    (mem_filter.mpr ⟨mem_univ x, rfl⟩))

lemma sum_quot {J : Type*} (s : Finset J) (f : J → ℝ) (d : ℝ) :
    (∑ j ∈ s, f j) / d = ∑ j ∈ s, f j / d := by
  simp only [div_eq_mul_inv, sum_mul]

/-- Normalizing separately on every fiber cancels its multiplicity exactly. -/
lemma fiber_cancel [Fintype V] {p : X → ℝ} (hp : ∀ x, 0 < p x)
    (v : X → V) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ x, p x / mass p v x * f (v x) ≤ ∑ i, f i := by
  rw [← sum_fiberwise univ v]
  refine sum_le_sum fun i _ => ?_
  let S := univ.filter (fun x => v x = i)
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [show univ.filter (fun x => v x = i) = ∅ from he, sum_empty]
    exact hf i
  have hs : 0 < ∑ x ∈ S, p x := sum_pos (fun x _ => hp x) hne
  calc
    _ = ∑ x ∈ S, p x / (∑ y ∈ S, p y) * f i := by
      refine sum_congr rfl fun x hx => ?_
      rw [mass, (mem_filter.mp hx).2]
    _ ≤ f i := by
      rw [← sum_mul, ← sum_quot, div_self hs.ne', one_mul]

variable [Fintype G]

/-- Averaging the mass of a report fiber amounts to counting weighted pairs. -/
lemma mean_mass (p : X → ℝ) (q : G → ℝ) (z : G → X → Z) (x : X) :
    ∑ g, q g * mass p (z g) x = ∑ y, p y * collision q z x y := by
  simp only [mass, sum_filter, collision, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun g _ => ?_
  by_cases h : z g y = z g x <;> simp [h, mul_comm]

/-- Only the column sum of the collision kernel matters. -/
lemma mean_ratio [Fintype V] {p : X → ℝ} (hp : ∀ x, 0 < p x)
    (hp1 : ∑ x, p x = 1) (q : G → ℝ) (v : X → V) (z : G → X → Z)
    (K : V → V → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hc : ∀ x y, collision q z x y ≤ K (v x) (v y))
    {B : ℝ} (hb : ∀ j, ∑ i, K i j ≤ B) :
    ∑ g, q g * (∑ x, p x * (mass p (z g) x / mass p v x)) ≤ B := by
  calc
    _ = ∑ x, p x / mass p v x * (∑ g, q g * mass p (z g) x) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
      ring
    _ = ∑ y, p y * (∑ x, p x / mass p v x * collision q z x y) := by
      simp only [mean_mass, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      ring
    _ ≤ ∑ y, p y * B := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hp y).le
      calc
        _ ≤ ∑ x, p x / mass p v x * K (v x) (v y) := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hc x y) ?_
          exact div_nonneg (hp x).le (mass_pos hp v x).le
        _ ≤ ∑ i, K i (v y) := fiber_cancel hp v (fun i => hK i (v y))
        _ ≤ B := hb (v y)
    _ = B := by rw [← sum_mul, hp1, one_mul]

/-- Tangent-line form of Jensen for a single likelihood ratio. -/
lemma price {r m B : ℝ} (hr : 0 < r) (hm : 0 < m) (hb : 0 < B) :
    B * (log r - log m - log B) ≤ r / m - B := by
  have ht := log_le_sub_one_of_pos (div_pos (div_pos hr hm) hb)
  rw [log_div (div_pos hr hm).ne' hb.ne', log_div hr.ne' hm.ne'] at ht
  refine (mul_le_mul_of_nonneg_left ht hb.le).trans_eq ?_
  field_simp

/-- This allows any positive column-sum bound and arbitrary finite labels.
No lower bound on the nonzero masses, or on conditional masses, is used. -/
theorem entropy_le_of_collision_kernel [Fintype V] {p : X → ℝ}
    (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (v : X → V) (z : G → X → Z) (K : V → V → ℝ)
    (hK : ∀ i j, 0 ≤ K i j)
    (hc : ∀ x y, collision q z x y ≤ K (v x) (v y))
    {B : ℝ} (hB : 0 < B) (hb : ∀ j, ∑ i, K i j ≤ B) :
    entropy p v ≤ given p q z + log B / log 2 := by
  have ht :
      ∑ g, q g * (∑ x, p x * (B * (log (mass p (z g) x) -
          log (mass p v x) - log B))) ≤
      ∑ g, q g * (∑ x, p x * (mass p (z g) x / mass p v x - B)) := by
    refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (hq g)
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x).le
    exact price (mass_pos hp _ _) (mass_pos hp _ _) hB
  have hmean := mean_ratio hp hp1 q v z K hK hc hb
  have he :
      B * ((∑ g, q g * (∑ x, p x * log (mass p (z g) x))) -
        (∑ x, p x * log (mass p v x)) - log B) ≤ 0 := by
    have hrewrite : ∀ u : X → ℝ, ∑ x, p x * (B * u x) = B * ∑ x, p x * u x := by
      intro u
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [hrewrite, mul_sub, sum_sub_distrib, ← sum_mul, hp1, hq1, one_mul] at ht
    have hpull : ∀ u : G → ℝ, ∑ g, q g * (B * u g) = B * ∑ g, q g * u g := by
      intro u
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hpull] at ht
    linarith only [ht, hmean]
  have hle := nonpos_of_mul_nonpos_right he hB
  unfold entropy given
  simp only [entropy, mul_div_assoc', ← sum_quot, mul_neg, sum_neg_distrib]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  linarith

end DistinctPressure.CollisionSum
