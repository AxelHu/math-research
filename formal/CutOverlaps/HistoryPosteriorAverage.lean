import CutOverlaps.HistoryPosteriorRows

/-! Averages over templates when the law of targets is fixed. The
number of guards and their laws may vary from template to template. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

namespace Template
variable {B : Type*} [Fintype B] {U : B → Type*} [∀ b, Fintype (U b)]
    {w : B → ℝ} {Q : ∀ b, U b → ℝ}
    {L M a : ℝ} {n k : ℕ}
    (hw : ∀ b, 0 ≤ w b) (norm : ∑ b, w b = 1)
    (hq : ∀ b g, 0 ≤ Q b g) (unit : ∀ b, ∑ g, Q b g = 1)

def average (w : B → ℝ) (p : X → ℝ) (Q : ∀ b, U b → ℝ) (c : X → C)
    (z : ∀ b, U b → X → Z) :=
  ∑ b, w b * reported p (Q b) c (z b)

include hw hq in
theorem average_nonneg (hp : ∀ i, 0 < p i) (c : X → C) (z : ∀ b, U b → X → Z) :
    0 ≤ average w p Q c z :=
  sum_nonneg fun b _ => mul_nonneg (hw b) (reported_nonneg hp (hq b) _ _)

variable [Fintype C] [Fintype V] [Nonempty V]
include hw hq norm unit

theorem row_average (hp : ∀ i, 0 < p i) (one : ∑ i, p i = 1)
    (c : X → C) (v : X → V) (z : ∀ b, U b → Row X k → Z)
    (bound : ∀ b x y, (∀ i, c (y i) = c (x i)) →
      collision (Q b) (z b) x y ≤ tolerance
        (L*hamming (fun i => v (x i)) (fun i => v (y i))))
    (hk : 0 < k) (pos : 0 < L) (wide : 1 ≤ M)
    (card : (Fintype.card V:ℝ) ≤ M^n) (nn : 0 ≤ a) :
    conditional p c v ≤ factor M n a L *
      (average w (wordLaw p k) Q (fun r i => c (r i)) z / k) +
      if 0 < conditional p c v then slack a n else 0 := by
  have le := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
    (row hp (hq b) one (unit b) c v (z b) (bound b) hk pos wide card nn) (hw b)
  simp only [mul_add,sum_add_distrib,←sum_mul,norm,one_mul] at le
  refine le.trans_eq ?_
  unfold average
  rw [sum_div,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

variable [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)] {u : ∀ i, Y i → ℝ}

theorem pure_average (hp : ∀ i j, 0 < u i j) (one : ∀ i, ∑ j, u i j = 1)
    (c : ∀ i, Y i → C) (v : ∀ i, Y i → V)
    (z : ∀ b, U b → (∀ i, Y i) → Z)
    (bound : ∀ b x y, Product.labels c y = Product.labels c x →
      collision (Q b) (z b) x y ≤ tolerance
        (L*hamming (Product.labels v x) (Product.labels v y)))
    (pos : 0 < L) (wide : 1 ≤ M) (card : (Fintype.card V:ℝ) ≤ M^n)
    (nn : 0 ≤ a) (hn : 1 ≤ n) (atom : ∀ i x, tolerance (a*n) ≤ u i x) :
    (1-tolerance n)/factor M n (a+2) L * (∑ i, conditional (u i) (c i) (v i)) ≤
      average w (Product.law u) Q (Product.labels c) z := by
  have le := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
    (Product.pure hp one (hq b) (unit b) c v (z b) (bound b) pos wide card nn hn atom) (hw b)
  rw [←sum_mul,norm,one_mul] at le
  exact le

end Template

end CutOverlaps.History.Posterior
