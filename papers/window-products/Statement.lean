import WindowProducts

/-!
# Window products, preprint 222

The first two statements exchange one slot in a finite coupling.
The next two check the signed insertion and finite information budget.
The last two deduce sparse indices from the separated row gains,
and uniform moving averages from sparsity at every positive threshold.
The local analytic test, conditional entropy identities, and covering
number comparisons are inputs proved on paper.
-/

namespace WindowProductStatements

open WindowProducts Finset

variable {Ω ι X P : Type*}

example [Fintype Ω] (μ : Ω → ℝ) (data : Ω → P) (out : Ω → X)
    (tag : Ω → Option ι) (flip : ι → Ω → Ω)
    (stable : ∀ i w, tag w = some i → tag (flip i w) = some i)
    (inv : ∀ i, Function.Involutive (flip i))
    (weight : ∀ i w, tag w = some i → μ (flip i w) = μ w)
    (fixed : ∀ i w, tag w = some i → data (flip i w) = data w)
    (f : P → X → ℝ) :
    ∑ w, μ w * f (data w) (out (selectedSwap tag flip w)) =
      ∑ w, μ w * f (data w) (out w) :=
  WindowProducts.selectedSwap_law μ data out tag flip stable inv weight fixed f

example [Fintype ι] (x : ι → Ω → ℝ)
    (tag : Ω → Option ι) (flip : ι → Ω → Ω)
    (other : ∀ i j w, tag w = some i → j ≠ i → x j (flip i w) = x j w)
    (w : Ω) (i : ι) (hi : tag w = some i) :
    (∑ j, x j (selectedSwap tag flip w)) - (∑ j, x j w) =
      x i (flip i w) - x i w :=
  WindowProducts.selectedSwap_difference x tag flip other w i hi

example (rv ρ rwrd Bv Bw d x c : ℝ)
    (hrv : rv ≠ 0) (hρ : ρ ≠ 0) (hrwrd : rwrd ≠ 0) :
    Bw + rwrd * (Bv + rv * (d + ρ * x)) =
      rwrd * (c + Bv + rv * d) + rwrd * rv * ρ *
        (x + (Bw / rwrd - c) / (ρ * rv)) :=
  WindowProducts.insert_signed rv ρ rwrd Bv Bw d x c hrv hρ hrwrd

example (H I p : ℕ → ℝ) (J : Finset ℕ)
    {n k a d lo hi g : ℕ} {B β η rate : ℝ}
    (monoH : Monotone H) (h0 : 0 ≤ H 0) (monoI : Monotone I)
    (hka : k ≤ a) (had : a ≤ d)
    (hp : ∀ j, 0 ≤ p j) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hr : 0 ≤ rate) (hB : 0 ≤ B)
    (levels : ∀ z ∈ J, z ≤ hi ∧ η ≤ p z)
    (enough : lo + n + a + g ≤ J.card)
    (span : lo ≤ hi)
    (rateBound : (↑(Icc lo hi).card : ℝ) * rate ≤ β * ((g : ℝ) * η))
    (localTest : ∀ j < n, H (j+a) - H (j+a-k) ≤ B →
      β * ∑ t ∈ Icc lo hi, p (t+(j+a)) ≤
        (↑(Icc lo hi).card : ℝ) * (I (j+d) - I j)) :
    rate * ((n : ℝ) * B - (k : ℝ) * H (n+d)) ≤
      B * (d : ℝ) * (I (n+d) - I 0) :=
  WindowProducts.scheduled_gain H I p J monoH h0 monoI hka had hp hη hβ hr hB levels enough span rateBound localTest

example (J : Set ℕ) {r C : ℕ} {gain budget : ℝ}
    (hr : 0 < r) (hg : 0 < gain) (bound : budget ≤ C * gain)
    (rows : ∀ b : ℕ, ∃ A : ℕ, ∀ a ≥ A, ∀ u ∈ range r,
      let l := ((visits J a b).filter fun j => j % r = u).card
      ∃ M : ℝ, 0 < M ∧ ∃ E : ℕ → ℝ,
        E l - E 0 ≤ budget * M ∧
        ∀ j < l, gain * M ≤ E (j+1) - E j) :
    Sparse J (r*C) :=
  WindowProducts.sparse_of_gains J hr hg bound rows

example (f : ℕ → ℝ) {U : ℝ} (hu : 0 < U)
    (upper : ∀ i, f i ≤ U)
    (sparse : ∀ δ : ℝ, 0 < δ → ∃ C, Sparse {i | δ < f i} C)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a,
      (∑ i ∈ Ico a (a+n), f i) ≤ ε * n :=
  WindowProducts.moving_averages f hu upper sparse he

end WindowProductStatements
