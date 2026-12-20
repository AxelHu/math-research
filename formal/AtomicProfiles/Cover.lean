import AtomicProfiles.Decode
import AtomicProfiles.Recover

/-! Finite concentration from the sampling inequalities at any finite horizon.
The public design and private code are explicit joint mass tables. -/

noncomputable section
namespace AtomicProfiles
open Finset Real

variable {A D : Type*} [Fintype A] [Fintype D] [DecidableEq A] {n J : ℕ}

abbrev StringAt (n J : ℕ) := Positions n J → Letter

def score (M : ℕ) (y : StringAt n J) :=
  ∑ j ∈ range J, rate M j * occurrences y j

def countMass (w : D → StringAt n J → A → ℝ) (j : ℕ) :=
  ∑ z, ∑ y, ∑ x, (occurrences y j:ℝ) * w z y x

omit [DecidableEq A] in
lemma bill_eq (w : D → StringAt n J → A → ℝ) (M : ℕ) :
    ∑ z, bill (score M) (w z) = ∑ j ∈ range J, rate M j * countMass w j := by
  simp only [bill, score, countMass, sum_mul, mul_sum, mul_assoc]
  have h (z y) :
      (∑ x, ∑ j ∈ range J, rate M j * ((occurrences y j:ℝ) * w z y x)) =
      (∑ j ∈ range J, ∑ x, rate M j * ((occurrences y j:ℝ) * w z y x)) :=
    sum_comm
  simp_rw [h]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm]

theorem finite_cover {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    {u d : ℕ → ℝ} {B δ : ℝ} (hB : 0 ≤ B)
    (hsmall : B * (2 / t + 8 * δ) ≤ 1/4)
    (hd : ∀ j, 0 ≤ d j) (hu : ∀ j, 0 ≤ u j) (hi : d 0 = m)
    (hs : ∀ j, d (j+1) ≤ 2 * u j + d j / 4)
    (hδ : ∑ j ∈ range J, rate m j * u j ≤ δ)
    (w : D → StringAt n J → A → ℝ) (dec : D → StringAt n J → A)
    (hw : ∀ z y x, 0 ≤ w z y x)
    (p : D → ℝ) (hrow : ∀ z x, ∑ y, w z y x = p z) (hp : ∑ z, p z = 1)
    (he : ∑ z, miss (dec z) (w z) ≤ (Fintype.card A:ℝ) / 4)
    (hc : ∀ j, countMass w j ≤ (Fintype.card A:ℝ) * B * d j) :
    (Fintype.card A:ℝ) ≤ 2 * (16^(t*m) * exp n) := by
  let c := score (n := n) (J := J) (t*m)
  have hn (y) : 0 ≤ c y := sum_nonneg
    (fun j _ => mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _))
  have hb : ∑ z, bill c (w z) ≤ (Fintype.card A:ℝ) / 4 := by
    rw [show c = score (n := n) (J := J) (t*m) from rfl, bill_eq]
    apply (expected_load (mul_nonneg (Nat.cast_nonneg _) hB) hm ht hd hu hi hs hc hδ).trans
    linarith only [mul_le_mul_of_nonneg_left hsmall
      (Nat.cast_nonneg (Fintype.card A) : (0:ℝ) ≤ _)]
  apply (decoder_bound c w dec hn hw p hrow hp he hb).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact short_count (Nat.mul_pos ht hm) _ (fun y hy => (mem_filter.mp hy).2)

end AtomicProfiles
