import SmoothImages.Product

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

variable {n : ℕ} {p : ι → ℝ}

theorem risk_head (hs : ∑ i, p i = 1) (W : (Fin (n + 1) → ι) → ℝ) :
    risk p W 0 = av (productWeight p n) (fun x => functional p (fun i => W (prepend i x))) := by
  rw [risk, product_av]
  simp only [change_head]
  rw [av_const hs]

theorem risk_tail (p : ι → ℝ) (W : (Fin (n + 1) → ι) → ℝ) (k : Fin n) :
    risk p W k.succ = av p (fun i => risk p (fun x => W (prepend i x)) k) := by
  simp only [risk]
  rw [product_av]
  simp only [change_tail]

variable {Ω : Type*} [Fintype Ω]

theorem av_sum (p : ι → ℝ) (f : ι → Ω → ℝ) :
    av p (fun i => ∑ j, f i j) = ∑ j, av p (fun i => f i j) := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Entropy tensorization for all positive observables of independent copies. -/
theorem tensorize (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (n : ℕ)
    (W : (Fin n → ι) → ℝ) (hW : ∀ x, 0 < W x) :
    functional (productWeight p n) W ≤ ∑ k, risk p W k := by
  induction n with
  | zero => simp [functional, productWeight]
  | succ n ih =>
      rw [Fin.sum_univ_succ, risk_head hs, add_comm (av _ _) _]
      have hprod := functional_split (W := W) (fun i x => prepend i x) hp hs
        (productWeight_pos hp n) (productWeight_sum hs n) hW (product_av p)
      refine hprod.trans (add_le_add ?_ (le_refl _))
      simp_rw [risk_tail]
      rw [← av_sum]
      exact av_le hp fun i => ih _ (fun x => hW (prepend i x))

/-- Change a specified random letter after averaging over that letter.
This leaves the full product expectation unchanged. -/
theorem refresh (hs : ∑ i, p i = 1) (n : ℕ) (k : Fin n)
    (F : (Fin n → ι) → ℝ) :
    av (productWeight p n) (fun x => av p (fun b => F (Function.update x k b))) =
      av (productWeight p n) F := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      rw [product_av, product_av p F]
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [change_head]
        rw [av_const hs]
        exact av_swap _ _ _
      · simp only [change_tail]
        exact congrArg (av p) (funext fun i => ih j (fun x => F (prepend i x)))

end SmoothImages
