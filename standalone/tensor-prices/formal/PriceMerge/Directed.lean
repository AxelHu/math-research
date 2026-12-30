module

public import PriceMerge.Coefficients

/-!
# Directed cost assumptions and removal of the proper coefficients

The only lower bound required from the application concerns a single
full-set generator at an allowed order. All upper bounds concern single
generators and may be used in either orientation. The cost of an
arbitrary sum is not assumed to be symmetric.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset

abbrev Cost := ∀ m : ℕ, Vec m → ℝ

/-- One signed coefficient at a prescribed subset. -/
def atom {m : ℕ} (S : Sites m) (t : ℤ) : Vec m :=
  fun T => if T = S then t else 0

/-- Cyclic directed costs. The order set A may omit any even orders.
The cost is only constrained on vectors supported on A. The estimates
on atoms allow arbitrary signed integer multiplicities. -/
structure System (A : ℕ → Prop) (d L : ℕ → ℝ) (q : Cost) : Prop where
  positive : ∀ r, A r → 0 < r
  even : ∀ r, A r → Even r
  d_nonneg : ∀ r, 0 ≤ d r
  L_nonneg : ∀ r, 0 ≤ L r
  nonneg : ∀ {m} {z : Vec m}, Supported A z → 0 ≤ q m z
  zero : ∀ m, q m 0 = 0
  subadd : ∀ {m} {z w : Vec m}, Supported A z → Supported A w →
    q m (z+w) ≤ q m z + q m w
  single : ∀ {m} (S : Sites m), A S.card → ∀ t : ℤ, q m (atom S t) ≤ d S.card * |(t : ℝ)|
  full : ∀ m, A m → ∀ t : ℤ, d m * |(t : ℝ)| ≤ L m * q m (atom univ t)
  merge_le : ∀ {m} {z : Vec (m+1)}, 1 < m+1 → Supported A z →
    ∀ a, q m (merge a z) ≤ q (m+1) z

variable {A : ℕ → Prop} {d L : ℕ → ℝ} {q : Cost} {m : ℕ} {z : Vec m}

/-- Restrict a vector to the coordinates in U. -/
def part (z : Vec m) (U : Finset (Sites m)) : Vec m :=
  fun S => if S ∈ U then z S else 0

theorem Supported.part (hz : Supported A z) (U : Finset (Sites m)) :
    Supported A (Merge.part z U) := by
  intro S hn
  exact hz S (fun he => hn (by simp [Merge.part,he]))

theorem Supported.atom (hz : Supported A z) (S : Sites m) :
    Supported A (Merge.atom S (z S)) := by
  intro T hn
  by_cases he : T = S
  · subst T
    exact hz S (by simpa only [Merge.atom,ite_true] using hn)
  exact (hn (by simp [Merge.atom,he])).elim

theorem part_insert {U : Finset (Sites m)} {S : Sites m} (h : S ∉ U) (z : Vec m) :
    part z (insert S U) = atom S (z S) + part z U := by
  funext T
  by_cases he : T = S
  · subst T
    simp [part,atom,h]
  simp [part,atom,he]

theorem remove_proper (z : Vec m) : atom univ (z univ) = z + part (-z) (proper m) := by
  funext S
  by_cases hs : S = univ
  · subst S
    simp [atom,part,proper]
  simp [atom,part,proper,hs]

theorem System.atom_le (h : System A d L q) (hz : Supported A z) (S : Sites m) :
    q m (atom S (z S)) ≤ |weighted d z S| := by
  by_cases he : z S = 0
  · have h0 : atom S (z S) = 0 := by ext; simp [atom,he]
    rw [h0,h.zero]
    exact abs_nonneg _
  rw [weighted,abs_mul,abs_of_nonneg (h.d_nonneg _)]
  exact h.single S (hz S he) _

theorem System.part_le (h : System A d L q) (hz : Supported A z) (U : Finset (Sites m)) :
    q m (part z U) ≤ ∑ S ∈ U, |weighted d z S| := by
  induction U using Finset.induction_on with
  | empty =>
    have he : part z ∅ = 0 := by ext; simp [part]
    rw [he,h.zero,sum_empty]
  | @insert S U hs ih =>
    rw [part_insert hs,sum_insert hs]
    exact (h.subadd (hz.atom S) (hz.part U)).trans (add_le_add (h.atom_le hz S) ih)

theorem System.reverse_part (h : System A d L q) (hz : Supported A z) (U : Finset (Sites m)) :
    q m (part (-z) U) ≤ ∑ S ∈ U, |weighted d z S| := by
  simpa only [weighted,Pi.neg_apply,Int.cast_neg,mul_neg,abs_neg] using h.part_le hz.neg U

theorem System.reverse_le (h : System A d L q) (hz : Supported A z) :
    q m (-z) ≤ mass d z := by
  have he : part (-z) univ = -z := by ext; simp [part]
  simpa only [he,mass] using h.reverse_part hz univ

/-- Add only the reverse of the proper part. Subadditivity places the
original directed cost on the right, never the cost of its reverse. -/
theorem System.full_le (h : System A d L q) (hz : Supported A z) :
    |weighted d z univ| ≤ L m * (q m z + ∑ S ∈ proper m, |weighted d z S|) := by
  by_cases hn : z univ = 0
  · rw [weighted,hn,Int.cast_zero,mul_zero,abs_zero]
    exact mul_nonneg (h.L_nonneg _) (add_nonneg (h.nonneg hz) (sum_nonneg fun _ _ => abs_nonneg _))
  have ha := hz univ hn
  rw [card_univ,Fintype.card_fin] at ha
  rw [weighted,card_univ,Fintype.card_fin,abs_mul,abs_of_nonneg (h.d_nonneg _)]
  refine (h.full m ha _).trans (mul_le_mul_of_nonneg_left ?_ (h.L_nonneg _))
  rw [remove_proper]
  exact (h.subadd hz (hz.neg.part _)).trans
    (add_le_add le_rfl (h.reverse_part hz _))

end PhasePrices.Merge
