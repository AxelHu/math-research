import DistinctPressure.CollisionSum.Kernel

/-! Factorized collision costs. There is no independence hypothesis on the
labels or on their coordinates. Only the public random data have a separate law.
The alphabet and per-mismatch price can depend on the coordinate. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {X G Z I A : Type*} [Fintype X] [Fintype G] [Fintype I]

def mismatch (a : ℝ) (u v : A) : ℝ := if u = v then 1 else a

lemma mismatch_nonneg {a : ℝ} (ha : 0 ≤ a) (u v : A) : 0 ≤ mismatch a u v := by
  unfold mismatch
  split
  · exact zero_le_one
  · exact ha

lemma mismatch_sum [Fintype A] (a : ℝ) (v : A) :
    ∑ u, mismatch a u v = 1 + ((Fintype.card A : ℝ) - 1) * a := by
  calc
    _ = ∑ u : A, (a + if u = v then 1 - a else 0) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = v <;> simp [mismatch, hu]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ v), sum_const,
        card_univ, nsmul_eq_mul]
      ring

lemma mismatch_factor_pos [Fintype A] [Nonempty A] {a : ℝ} (ha : 0 ≤ a) :
    0 < 1 + ((Fintype.card A : ℝ) - 1) * a := by
  have hs : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hs) ha)

theorem entropy_le_of_product_collision {V : I → Type*} [∀ i, Fintype (V i)]
    [∀ i, Nonempty (V i)] {p : X → ℝ} (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (v : X → ∀ i, V i) (z : G → X → Z) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ x y, collision q z x y ≤ ∏ i, mismatch (a i) (v x i) (v y i)) :
    entropy p v ≤ given p q z +
      ∑ i, log (1 + ((Fintype.card (V i) : ℝ) - 1) * a i) / log 2 := by
  let K := fun (u w : ∀ i, V i) => ∏ i, mismatch (a i) (u i) (w i)
  let b := fun i => 1 + ((Fintype.card (V i) : ℝ) - 1) * a i
  have hb (i : I) : 0 < b i := mismatch_factor_pos (ha i)
  have hsum (w : ∀ i, V i) : ∑ u, K u w ≤ ∏ i, b i := by
    apply le_of_eq
    have hprod := Fintype.prod_sum (κ := V) (fun i u => mismatch (a i) u (w i))
    simpa only [mismatch_sum] using hprod.symm
  have h := entropy_le_of_collision_kernel hp hp1 hq hq1 v z K
    (fun u w => prod_nonneg fun i _ => mismatch_nonneg (ha i) _ _) hc
    (prod_pos fun i _ => hb i) hsum
  rw [log_prod (fun i _ => (hb i).ne'), sum_quot] at h
  exact h

/-- The number of positions at which two label vectors differ. -/
def hamming (u w : I → A) : ℕ := (univ.filter fun i => u i ≠ w i).card

lemma mismatch_prod (a : ℝ) (u w : I → A) :
    ∏ i, mismatch a (u i) (w i) = a ^ hamming u w := by
  unfold mismatch hamming
  rw [prod_ite, prod_const_one, one_mul, prod_const]

/-- The uniform alphabet version of the Shannon estimate. -/
theorem entropy_le_of_hamming [Fintype A] [Nonempty A]
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (v : X → I → A) (z : G → X → Z) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ x y, collision q z x y ≤ a ^ hamming (v x) (v y)) :
    entropy p v ≤ given p q z +
      Fintype.card I * (log (1 + ((Fintype.card A : ℝ) - 1) * a) / log 2) := by
  have h := entropy_le_of_product_collision (V := fun _ : I => A)
    hp hp1 hq hq1 v z (a := fun _ => a) (fun _ => ha)
    (fun x y => by rw [mismatch_prod]; exact hc x y)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  exact h

end DistinctPressure.CollisionSum
