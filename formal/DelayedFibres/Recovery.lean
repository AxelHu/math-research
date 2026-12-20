import DelayedFibres.Noise

/-! Weighted recovery of a binary pair after only two noisy scalar sums were measured. -/
noncomputable section
namespace DelayedFibres

open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap DiagonalDimension

variable {Ω K X Y : Type*} [Fintype Ω] (μ : Law Ω)
variable (k : Ω → K) (t u v r s a c : Ω → ℝ)

/-- Here t,u,v are the sums from the m copies. The observation and the nonzero
coefficient may depend on the background k. The second equation is written after
scaling t inside v, so the proof also handles negative rational coefficients. -/
theorem recovered_pair (θ scale d : K → ℝ)
    (hθ : ∀ w, θ (k w) ≠ 0)
    (hv : ∀ w, v w = u w + θ (k w) * (t w + c w))
    (ha : ∀ w, a w + scale (k w) * (t w + c w) = d (k w)) :
    CE μ k (finer a c) ≤
      CE μ k t + (CE μ k (r + v) + CE μ (finer k t) (s + u)
       - CE μ (finer (finer k t) (finer v u)) (finer r s) + CE μ k (r - s)) := by
  have hm : CE μ (finer k t) (finer a c) ≤ CE μ (finer k t) (v - u - t) := by
    apply CE_mono
    intro x y h he
    have hk : k x = k y := (Prod.mk.inj h).1
    have ht : t x = t y := (Prod.mk.inj h).2
    change v x - u x - t x = v y - u y - t y at he
    rw [hv, hv, add_sub_cancel_left, add_sub_cancel_left, hk, ht] at he
    have hc := add_left_cancel (mul_left_cancel₀ (hθ y) (sub_left_inj.mp he))
    have hax := ha x
    rw [hk, ht, hc, ← ha y] at hax
    exact Prod.ext (add_right_cancel hax) hc
  have hb : CE μ k (finer a c) ≤ CE μ k (finer t (finer a c)) :=
    CE_mono _ _ _ _ (fun _ _ _ h => (Prod.mk.inj h).2)
  rw [CE_chain μ k t] at hb
  exact hb.trans (add_le_add le_rfl (hm.trans (remove_noise μ k t u v r s)))

end DelayedFibres
