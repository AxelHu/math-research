import EntropyIncrements.Countable.Truncation

/-!
# Countable label laws of finite entropy

The relevant dominating weight is logarithmic in the reciprocal atom
mass. It is stable under taking independent copies, and so controls
both the score and the two-copy expression for the projected variance.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

structure Law (α : Type*) where
  p : α → ℝ
  pos : ∀ i, 0 < p i
  total : HasSum p 1
  finite : Summable fun i => p i * (-log (p i))

namespace Law

variable {α : Type*} (P : Law α)

def mean (f : α → ℝ) := ∑' a, P.p a * f a

def second (f : α → ℝ) := P.mean fun a => f a ^ 2

def variance (f : α → ℝ) := P.second f - P.mean f ^ 2

theorem le_one (i : α) : P.p i ≤ 1 := by
  rw [← P.total.tsum_eq]
  exact P.total.summable.le_tsum i (fun j _ => (P.pos j).le)

theorem log_nonpos (i : α) : log (P.p i) ≤ 0 :=
  Real.log_nonpos (P.pos i).le (P.le_one i)

theorem copies_summable : Summable fun x : α × α => P.p x.1 * P.p x.2 :=
  P.total.summable.mul_of_nonneg P.total.summable (fun i => (P.pos i).le)
    (fun i => (P.pos i).le)

theorem copies_total : HasSum (fun x : α × α => P.p x.1 * P.p x.2) 1 := by
  have h := P.total.mul_eq P.total P.copies_summable.hasSum
  rw [one_mul] at h
  exact h.symm ▸ P.copies_summable.hasSum

theorem copies_finite : Summable fun x : α × α =>
    P.p x.1 * P.p x.2 * (-log (P.p x.1 * P.p x.2)) := by
  have hp : 0 ≤ P.p := fun i => (P.pos i).le
  have hh : 0 ≤ (fun i => P.p i * (-log (P.p i))) :=
    fun i => mul_nonneg (P.pos i).le (neg_nonneg.mpr (P.log_nonpos i))
  refine ((P.finite.mul_of_nonneg P.total.summable hh hp).add
    (P.total.summable.mul_of_nonneg P.finite hp hh)).congr fun i => ?_
  rw [log_mul (P.pos _).ne' (P.pos _).ne']
  ring

def copies : Law (α × α) where
  p i := P.p i.1 * P.p i.2
  pos i := mul_pos (P.pos i.1) (P.pos i.2)
  total := P.copies_total
  finite := P.copies_finite

/-- The additive parameter b will be the square of the common noise. -/
def cap (b : ℝ) (a : α) := b - 2 * log (P.p a)

theorem cap_pos {b : ℝ} (hb : 0 ≤ b) (a : α) : 0 ≤ P.cap b a := by
  unfold cap
  linarith only [hb,P.log_nonpos a]

theorem cap_le {b : ℝ} {a : α} {x : α × α} (h : P.copies.p x ≤ P.p a) :
    P.cap b a ≤ P.copies.cap b x := by
  unfold cap
  linarith only [log_le_log (P.copies.pos x) h]

theorem cap_sum (b : ℝ) : Summable fun i => P.p i * P.cap b i := by
  refine ((P.total.summable.mul_right b).add (P.finite.mul_left 2)).congr fun i => ?_
  unfold cap
  ring

theorem mean_cap (b : ℝ) : P.mean (P.cap b) = b + 2 * (∑' i, P.p i * (-log (P.p i))) := by
  have h := (P.total.mul_right b).add (P.finite.hasSum.mul_left 2)
  rw [one_mul] at h
  refine Eq.trans ?_ h.tsum_eq
  apply tsum_congr
  intro a
  unfold cap
  ring

theorem abs_le_cap {f : α → ℝ} {b : ℝ} (h : ∀ i, f i ^ 2 ≤ P.cap b i) (i : α) :
    |f i| ≤ P.cap (b+1) i := by
  have hi := h i
  unfold cap at *
  nlinarith only [hi,sq_nonneg (|f i|-1),sq_abs (f i),sq_nonneg (f i)]

theorem bounded_sum {f : α → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ P.cap b i) :
    Summable (fun a => P.p a * f a) := by
  refine (P.cap_sum b).of_norm_bounded fun a => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (P.pos a)]
  exact mul_le_mul_of_nonneg_left (h a) (P.pos a).le

end Law

end EntropyIncrements.Gauss.Factors
