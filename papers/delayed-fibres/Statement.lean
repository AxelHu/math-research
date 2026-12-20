import DelayedFibres

/-! Reader entry points for the finite arguments of Preprint #250.
The power saving and its asymptotic corollaries are proved in the paper. -/
noncomputable section
namespace DelayedFibres.Statement

open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension
open DelayedFibres

variable {Ω K G D : Type*} [Fintype Ω] [AddCommGroup G] [AddCommGroup D]
variable (μ : Law Ω)

/-- Conditioning on a sum, with any prior observation. -/
theorem shared_sum (k : Ω → K) (a : D →+ G) (u : Ω → G) (v : Ω → D)
    (ha : Function.Injective a) :
    mean μ (fun x => CE (resample (post μ k x) (anchor a u v))
      (fun t => anchor a u v t.1) (difference v)) ≤
      CE μ k (anchor a u v) + 2 * (CE μ k u + CE μ k v - CE μ k (finer u v)) :=
  conditional_anchor μ k a u v ha

/-- A sum of m independent copies inside each fibre. -/
theorem many_samples (a : D →+ G) (u : Ω → G) (v : Ω → D)
    (m : ℕ) (ha : Function.Injective a) :
    mean μ (fun x => (iid (Fin m) (post μ (anchor a u v) x)).H (rowSum v m)) ≤
      CE μ (anchor a u v) v + m *
        (μ.H (anchor a u v) + 2 * (μ.H u + μ.H v - μ.H (finer u v))
           - CE μ (anchor a u v) v) :=
  anchored_sum μ v m a u ha

/-- Recovery with coefficients allowed to depend on the given observation. -/
theorem readout (k : Ω → K) (t u v r s a c : Ω → ℝ) (θ scale d : K → ℝ)
    (hθ : ∀ w, θ (k w) ≠ 0)
    (hv : ∀ w, v w = u w + θ (k w) * (t w + c w))
    (ha : ∀ w, a w + scale (k w) * (t w + c w) = d (k w)) :
    CE μ k (finer a c) ≤
      CE μ k t + (CE μ k (r + v) + CE μ (finer k t) (s + u)
       - CE μ (finer (finer k t) (finer v u)) (finer r s) + CE μ k (r - s)) :=
  recovered_pair μ k t u v r s a c θ scale d hθ hv ha

theorem exact_histories {α : Type*} (raw : Finset α) (a c : α → ℝ) (l : ℝ)
    {g : ℕ} (bound : ∀ y, (fibre raw a c l y).card ≤ g) (ys : List ℝ) :
    (terminal raw a c l ys).card ≤ g ^ ys.length ∧
    (nextValues raw a c l (terminal raw a c l ys)).card ≤ g ^ ys.length * raw.card :=
  ⟨terminal_count raw a c l bound ys, visible_count raw a c l bound ys⟩

#print axioms shared_sum
#print axioms many_samples
#print axioms readout
#print axioms exact_histories

end DelayedFibres.Statement
