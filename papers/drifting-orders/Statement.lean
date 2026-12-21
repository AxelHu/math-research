import PhaseLattices

/-! Lattice form, closed-ball estimate and Gaussian majorants in Lemma 5.1. -/

open PhaseLattices
open Filter
open scoped Topology

#check PhaseLattices.energy_nonneg
#check PhaseLattices.residue_injective
#check PhaseLattices.packing
#check PhaseLattices.shellConstant_nonneg
#check PhaseLattices.gaussian_tail
#check PhaseLattices.gaussian_bound
#check PhaseLattices.tail_tendsto_zero
#check PhaseLattices.gaussian_tendsto_one
#check PhaseLattices.compare_energy
#check PhaseLattices.gaussian_growth
#check PhaseLattices.shifted_window
#check PhaseLattices.uniform_window

variable {ι : Type*} [Fintype ι]

/-- The cutoff estimate for a finite selection, with all input coefficients exposed. -/
example {A R L : ℝ} {e D : ι → ℝ} (hA : 0 ≤ A) (hD : ∀ i, 0 ≤ D i)
    (hL : 0 < L) (hsep : ∀ v : Point ι, v ≠ 0 →
      L ≤ A * (v none : ℝ)^2 + ∑ i, D i * ((v none : ℝ) * e i - v (some i))^2)
    (hR : 0 ≤ R) (s : Finset (Point ι)) (hs : ∀ v ∈ s, energy A e D v ≤ R^2) :
    (s.card : ℝ) ≤ (1 + 2 * R / Real.sqrt L)^(Fintype.card ι + 1) :=
  packing hA hD hL hsep hR s hs

/-- The shift u = s + i, with H the square of the logarithm in the paper. -/
example {α s i H L c : ℝ} {e D : ι → ℝ} (hα : 0 < α) (hs : 0 < s)
    (hi : 0 ≤ i) (hH : 0 < H) (hD : ∀ j, 0 ≤ D j) (hL : 0 < L)
    (hsep : Separated (α / (s * H)) e D L) (hc : 0 < c) :
    ∑' v : Point ι, Real.exp (-c * (1 / ((s + i) * H) * (v none : ℝ)^2 +
        ∑ j, D j * ((v none : ℝ) * e j - v (some j))^2)) ≤
      ((1 + 2 / Real.sqrt L)^(Fintype.card ι + 1) * shellConstant (Fintype.card ι + 1) c) *
        (1 + Real.sqrt (α * (s + i) / s))^(Fintype.card ι + 1) :=
  (shifted_window hα hs (add_pos_of_pos_of_nonneg hs hi) hH hD hL hsep hc).2

/-- The actual Gaussian sums converge to one for arbitrary varying coefficients. -/
example {a L : ℕ → ℝ} {x D : ℕ → ι → ℝ} {c : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hD : ∀ n i, 0 ≤ D n i)
    (hsep : ∀ n, Separated (a n) (x n) (D n) (L n)) (hc : 0 < c)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => ∑' v, Real.exp (-c * energy (a n) (x n) (D n) v)) atTop (𝓝 1) :=
  gaussian_tendsto_one ha hD (Eventually.of_forall hsep) hc hL
