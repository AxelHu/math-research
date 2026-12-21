import SliceWindows.BadStarts

/-!
# Conditional information on a sample path

For a given final observation at n, post n is the sequence of conditional
one-step informations.  The two relations in Compatible are the short
chain rule and domination of later posterior increases by a single jump.
The estimate for exceptional starts is proved in BadStarts.
-/

open Finset Filter
open scoped Classical

noncomputable section

namespace SliceWindows

structure Readout where
  source : ℕ → ℝ
  post : ℕ → ℕ → ℝ
  project : ℕ → ℕ → ℝ
  landing : ℕ → ℕ → ℝ
  jump : ℕ → ℕ → ℝ

namespace Readout

variable {x : Readout} {t β ε : ℝ} {n i l b : ℕ}

structure Compatible (x : Readout) : Prop where
  source_nonneg : ∀ i, 0 ≤ x.source i
  project_nonneg : ∀ i l, 1 ≤ l → 0 ≤ x.project i l
  short : ∀ i l, 1 ≤ l → segment (x.post (i+l)) i l =
    segment x.source i l + x.landing i l - x.project i l
  later : ∀ i l n, 1 ≤ l → i+l ≤ n →
    segment (x.post n) i l ≤ segment (x.post (i+l)) i l + x.jump i l

def Fails (x : Readout) (t β ε : ℝ) (i l : ℕ) : Prop :=
  Good x.source t ε i l ∧ x.project i l < (β-6*ε)*l

def flag (x : Readout) (t β ε : ℝ) (i l : ℕ) : ℝ :=
  if x.Fails t β ε i l then 1 else 0

def excess (y a : ℝ) : ℝ := max (y-a) 0

/-- One cost for every future resolution, including a zero convention
at length 0. -/
def cost (x : Readout) (t β ε : ℝ) (i l : ℕ) : ℝ :=
  β * x.flag t β ε i l +
    (excess (x.landing i l) (ε*l) + excess (x.jump i l) (ε*l)) / l

lemma cost_nonneg (x : Readout) (t ε : ℝ) (hβ : 0 ≤ β) (i l : ℕ) :
    0 ≤ x.cost t β ε i l := by
  have hf : 0 ≤ x.flag t β ε i l := by unfold flag; split <;> norm_num
  exact add_nonneg (mul_nonneg hβ hf)
    (div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by positivity))

lemma Compatible.projection_charge (hx : x.Compatible) (he : 0 < ε)
    (hl : 1 ≤ l) (i : ℕ) :
    (β-6*ε)*l - x.project i l ≤
      β*l*bad x.source t ε l i + β*x.flag t β ε i l*l := by
  have hp := hx.project_nonneg i l hl
  have hn : 0 ≤ ε*l := by positivity
  by_cases hg : Good x.source t ε i l
  · by_cases hf : x.project i l < (β-6*ε)*l
    · simp only [bad, if_pos hg, flag, if_pos (show x.Fails t β ε i l from ⟨hg,hf⟩)]
      linarith
    · simp only [bad, if_pos hg, flag, Fails, hf, and_false, if_false]
      linarith
  · simp only [bad, flag, Fails, hg, false_and, if_false]
    linarith

/-- The pointwise estimate (keybound), in unnormalized information units. -/
theorem Compatible.keybound (hx : x.Compatible) (he : 0 < ε) (hβ : 0 ≤ β)
    (hl : 1 ≤ l) (hi : i+l ≤ n) :
    max (segment (x.post n) i l - (t-β)*l) 0 ≤
      |segment x.source i l - t*l| + 8*ε*l +
      β*l*bad x.source t ε l i + x.cost t β ε i l*l := by
  have hn : 0 ≤ bad x.source t ε l i := by unfold bad; split <;> norm_num
  have hc := x.cost_nonneg t ε hβ i l
  refine max_le ?_ (by positivity)
  have hchain := hx.later i l n hl hi
  rw [hx.short i l hl] at hchain
  have hr : (l : ℝ) ≠ 0 := by positivity
  rw [cost, add_mul, div_mul_cancel₀ _ hr]
  have hL : x.landing i l - ε*l ≤ excess (x.landing i l) (ε*l) := le_max_left _ _
  have hB : x.jump i l - ε*l ≤ excess (x.jump i l) (ε*l) := le_max_left _ _
  linarith [hx.projection_charge (β := β) (t := t) he hl i,
    le_abs_self (segment x.source i l - t*l)]

/-- The three finite expenses are an ordinary spatial deviation, the cost
of failed prefix tests and a single nonnegative sample array. -/
theorem Compatible.finite_bound (hx : x.Compatible) (he : 0 < ε) (hβ : 0 ≤ β)
    (hl : 1 ≤ l) (n : ℕ) :
    upperCost (x.post n) (t-β) n l ≤
    absCost x.source t n l + 8*ε*n*l +
    β*l*(∑ i ∈ starts n l, bad x.source t ε l i) +
    (∑ i ∈ starts n l, x.cost t β ε i l)*l := by
  have h : upperCost (x.post n) (t-β) n l ≤
      ∑ i ∈ starts n l, (|segment x.source i l - t*l| + 8*ε*l +
        β*l*bad x.source t ε l i + x.cost t β ε i l*l) :=
    sum_le_sum fun _ hi => hx.keybound he hβ hl (mem_starts.mp hi)
  have hcard : ((starts n l).card : ℝ) ≤ n := by
    exact_mod_cast (show (starts n l).card ≤ n by simp [starts]; omega)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul] at h
  unfold absCost
  linarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 8*ε*l by positivity)]

/-- Uniform finite inequality.  Only the spatial mean at b and l and the
aggregate test cost appear as data. -/
theorem Compatible.combine (hx : x.Compatible) (ht : 0 ≤ t)
    (he : 0 < ε) (he1 : ε ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hb : 1 ≤ b) (hbl : b ≤ l) (hl : t*b ≤ ε*l)
    (hs : absCost x.source t n b ≤ ε^2*n*b)
    (hs' : absCost x.source t n l ≤ ε^2*n*l)
    (hc : (∑ i ∈ starts n l, x.cost t β ε i l) ≤ ε*n) :
    upperCost (x.post n) (t-β) n l ≤ 11*ε*n*l := by
  have hbad := (bad_starts_le hx.source_nonneg ht he hb hbl hl).trans hs
  have hcount : ∑ i ∈ starts n l, bad x.source t ε l i ≤ ε*n := by
    apply le_of_mul_le_mul_left _ (show 0 < ε*b by positivity)
    linarith
  have hpay := mul_le_mul_of_nonneg_left hcount (show 0 ≤ β*l by positivity)
  have hshort : ε^2*n*l ≤ ε*n*l := by
    nlinarith only [mul_le_mul_of_nonneg_right he1 (show 0 ≤ ε*n*l by positivity)]
  linarith [hx.finite_bound (t := t) he hβ (le_trans hb hbl) n,
    mul_le_mul_of_nonneg_right hβ1 (show 0 ≤ ε*n*l by positivity),
    mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ l by positivity)]

end Readout
end SliceWindows
