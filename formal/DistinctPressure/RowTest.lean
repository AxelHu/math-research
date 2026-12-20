import DistinctPressure.ComponentEntropy
import DistinctPressure.ScaleTail

/-!
# A guarded row at one resolution

The probability space for all the guard and template choices and the output
alphabet can vary from one resolution to the next. The real information
bounds here are the two analytic inputs: testing the fine label, and comparing
the same observation above and below with sums of single-packet information.
-/

noncomputable section

namespace DistinctPressure.Scale

open Finset CollisionSum

variable {X : Type*} [Fintype X] [MetricSpace X] {p : X → ℝ} {A : ℝ → ℝ}
  {R b ε ζ C x : ℝ}

def span (A : ℝ → ℝ) (ζ x : ℝ) : ℝ :=
  A ((2 + 6 * ζ) * x) - A ((1 - ζ) * x)

lemma span_nonneg (ha : Monotone A) (hz : 0 < ζ) (hx : 0 ≤ x) :
    0 ≤ span A ζ x :=
  sub_nonneg.mpr (ha (mul_le_mul_of_nonneg_right (by linarith) hx))

structure RowTest (p : X → ℝ) (A : ℝ → ℝ) (R b ε ζ C x : ℝ) where
  k : ℕ
  extra : ℕ
  width : x ^ 2 ≤ k
  length : ((k + extra : ℕ) : ℝ) ≤ (1 + ε / 10) * k
  Guard : Type
  Output : Type
  [finite : Fintype Guard]
  law : Guard → ℝ
  nonneg : ∀ g, 0 ≤ law g
  total : ∑ g, law g = 1
  report : Guard → Row X k → Output
  witness : ∀ u v : Row X k, (∀ i, part R x (v i) = part R x (u i)) →
    guardWitness law report (part R (2 * x)) b u v
  observed : ℝ
  test : (1 - ε / 10) *
    reported (wordLaw p k) law (fun r i => part R x (r i)) report ≤ observed + C
  packets : observed ≤ ((k + extra : ℕ) : ℝ) * span A ζ x

attribute [instance] RowTest.finite

lemma adjusted_price {k v d c r : ℝ} (hε : 0 < ε) (hε' : ε < 1/2)
    (hx : 0 < x) (hc : 0 ≤ c) (hw : x^2 ≤ k) (hd : 0 ≤ d)
    (hs : v ≤ (1 + ε / 10) * k)
    (ht : (1 - ε / 10) * r ≤ v * d + c) :
    r ≤ k * ((1 + ε) * d + (2 * c) / x ^ 2) := by
  have hk : 0 ≤ k := (sq_nonneg _).trans hw
  have hm : 1 + ε / 10 ≤ (1 - ε / 10) * (1 + ε) := by
    nlinarith only [hε, hε']
  have h₁ := mul_le_mul_of_nonneg_right
    (hs.trans (mul_le_mul_of_nonneg_right hm hk)) hd
  have h₂ : c ≤ (1 - ε / 10) * k * (2 * c / x ^ 2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < x ^ 2)).mpr
    have h' : x ^ 2 ≤ (1 - ε / 10) * k * 2 := by
      nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hε'.le) hk, hk]
    linarith only [mul_le_mul_of_nonneg_left h' hc]
  apply le_of_mul_le_mul_left _ (by linarith only [hε'] : 0 < 1 - ε / 10)
  linarith only [h₁, h₂, ht]

theorem RowTest.charge [Nonempty X] (h : RowTest p A R b ε ζ C x)
    (hp : ∀ u, 0 < p u) (hp' : ∑ u, p u = 1)
    (ha : Monotone A) (hR : 0 < R) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hε : 0 < ε) (hε' : ε < 1/2) (hz : 0 < ζ) (hC : 0 ≤ C) (hx : 0 < x) :
    score p R (2 * x) - score p R x ≤
      (1 + ε) * span A ζ x + 2 * C / x ^ 2 +
      penalty X (2 * b) * (count X R (2 * x) - count X R x) := by
  have hpos : 0 ≤ 2 * b := by positivity
  have hd := span_nonneg ha hz hx.le
  apply price_step p hR hx.le (by positivity) (penalty_nonneg hpos)
  have hs := row_entropy hp hp' h.nonneg h.total (part R x) (part R (2 * x))
    h.report hpos (fun u v hu => collision_of_guardWitness h.nonneg hb hb' (h.witness u v hu))
  have ht := adjusted_price hε hε' hx hC h.width hd h.length
    (h.test.trans (add_le_add_left h.packets C))
  have hk : (0 : ℝ) < h.k := lt_of_lt_of_le (by positivity) h.width
  apply le_of_mul_le_mul_left _ hk
  rw [mul_add (h.k : ℝ) (_ + _)]
  exact hs.trans (add_le_add_left ht _)

end DistinctPressure.Scale
