import CutOverlaps.HistoryPosteriorProduct
import CutOverlaps.HistoryPosteriorSlack

/-! A guard estimate without additive error when every nonzero
one-coordinate atom has the stipulated lower bound. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}


namespace Product
variable [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {u : ∀ i, Y i → ℝ}

variable [Fintype C] [Fintype A] [Nonempty A] {L M b : ℝ} {n : ℕ}
    (hp : ∀ i j, 0 < u i j) (total : ∀ i, ∑ j, u i j = 1)
    (hq : ∀ g, 0 ≤ q g) (unit : ∑ g, q g = 1)
include hp total hq unit

theorem pure (c : ∀ i, Y i → C) (v : ∀ i, Y i → A)
    (z : G → (∀ i, Y i) → Z)
    (bound : ∀ x y, labels c y = labels c x →
      collision q z x y ≤ tolerance (L*hamming (labels v x) (labels v y)))
    (pos : 0 < L) (wide : 1 ≤ M) (card : (Fintype.card A:ℝ) ≤ M^n)
    (nn : 0 ≤ b) (hn : 1 ≤ n) (atom : ∀ i a, tolerance (b*n) ≤ u i a) :
    (1-tolerance n)/factor M n (b+2) L * (∑ i, conditional (u i) (c i) (v i)) ≤
      reported (law u) q (labels c) z := by
  let f := fun i => conditional (u i) (c i) (v i)
  let s := univ.filter fun i => 0 < f i
  have witness (i : I) (a d : Y i) (eq : c i d = c i a) (ne : v i a ≠ v i d) :
      tolerance (b*n) ≤ f i := split_cost (hp i) (c i) (v i) eq ne (atom i)
  have known (x y : ∀ i, Y i) (eq : labels c y = labels c x) (i : I) (hi : i ∉ s) :
      labels v x i = labels v y i := by
    by_contra ne
    exact hi (mem_filter.mpr ⟨mem_univ _,(tolerance_pos _).trans_le
      (witness i _ _ (congrFun eq i) ne)⟩)
  have main := short (positive hp) hq (mass_one total) unit s known bound pos wide
    card (show 0 ≤ b+2 by positivity)
  rw [conditional_labels hp total] at main
  have tax (i : I) (hi : i ∈ s) : tolerance (b*n) ≤ f i := by
    by_contra! small
    have fixed (a d : Y i) (h : c i d = c i a) : v i d = v i a :=
      Classical.byContradiction fun ne => small.not_ge (witness i d a h.symm ne)
    have e : f i = 0 := by
      unfold f conditional
      rw [entropy_same (v := fun t => (c i t,v i t)) (w := c i) (u i)
        (fun a d => ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h (fixed a d h)⟩),sub_self]
    exact (mem_filter.mp hi).2.ne' e
  have pay : s.card * slack (b+2) n ≤ tolerance n * ∑ i, f i := by
    rw [←nsmul_eq_mul,←sum_const,mul_sum]
    refine le_trans (sum_le_sum (fun i hi => (slack_atom b hn).trans
      (mul_le_mul_of_nonneg_left (tax i hi) (tolerance_pos _).le))) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ =>
      mul_nonneg (tolerance_pos _).le (conditional_nonneg (hp i) _ _))
  rw [div_mul_eq_mul_div,div_le_iff₀' (factor_positive wide (by positivity) pos n)]
  unfold f at pay
  linarith only [main,pay]

end Product

end CutOverlaps.History.Posterior
