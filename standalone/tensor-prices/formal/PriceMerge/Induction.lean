module

public import PriceMerge.Directed
public import PriceMerge.Aggregate

/-!
# Induction on the ambient number of sites

The constants do not depend on the vector, on the weights d, or on
the particular directed cost. Orders below a prescribed starting
order have constant one.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset

/-- Recursion step for the loss in the coefficient estimate. -/
def grow (m : ℕ) (L C : ℝ) : ℝ :=
  L + (1+L) * ((m : ℝ)^2 / 2) * C

def constant (first : ℕ) (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => if m+1 < first then 1 else grow (m+1) (L (m+1)) (constant first L m)

theorem constant_nonneg {L : ℕ → ℝ} (hL : ∀ n, 0 ≤ L n) (first m : ℕ) :
    0 ≤ constant first L m := by
  induction m with
  | zero => rw [constant]; exact zero_le_one
  | succ m ih =>
    rw [constant]
    split
    · exact zero_le_one
    have hn := hL (m+1)
    unfold grow
    positivity

variable {A : ℕ → Prop} {d L : ℕ → ℝ} {q : Cost} {m : ℕ}

/-- A vector with no available order vanishes identically. -/
theorem Supported.below {z : Vec m} (hz : Supported A z) {first : ℕ}
    (ha : ∀ r, A r → first ≤ r) (hm : m < first) : z = 0 := by
  funext S
  change z S = 0
  by_contra hn
  have hle := S.card_le_univ
  rw [Fintype.card_fin] at hle
  exact hm.not_ge ((ha _ (hz S hn)).trans hle)

/-- Applying the preceding level to every merge controls the entire
proper part, without assuming a bound on any original coefficient. -/
theorem System.proper_le (h : System A d L q) {C : ℝ} (hc : 0 ≤ C)
    (ih : ∀ w : Vec m, Supported A w → mass d w ≤ C * q m w)
    (hm : 1 < m+1) {z : Vec (m+1)} (hz : Supported A z) :
    ∑ S ∈ proper (m+1), |weighted d z S| ≤
      ((m+1 : ℕ) : ℝ)^2 / 2 * (C * q (m+1) z) := by
  apply proper_of_merges hm (fun S hn => h.even _ (hz S hn))
  intro a
  exact (ih _ (hz.merge a)).trans (mul_le_mul_of_nonneg_left (h.merge_le hm hz a) hc)

theorem System.step (h : System A d L q) {C : ℝ} (hc : 0 ≤ C)
    (ih : ∀ w : Vec m, Supported A w → mass d w ≤ C * q m w)
    (hm : 1 < m+1) {z : Vec (m+1)} (hz : Supported A z) :
    mass d z ≤ grow (m+1) (L (m+1)) C * q (m+1) z := by
  have hp := h.proper_le hc ih hm hz
  have hf := (h.full_le hz).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) (h.L_nonneg _))
  have he : mass d z = (∑ S ∈ proper (m+1), |weighted d z S|) + |weighted d z univ| :=
    (sum_erase_add univ _ (mem_univ univ)).symm
  rw [he]
  refine (add_le_add hp hf).trans ?_
  exact le_of_eq (by unfold grow; ring)

/-- The full weighted mass is bounded by one orientation of q. -/
theorem System.mass_le (h : System A d L q) {first : ℕ} (hfirst : 2 ≤ first)
    (ha : ∀ r, A r → first ≤ r) {z : Vec m} (hz : Supported A z) :
    mass d z ≤ constant first L m * q m z := by
  induction m with
  | zero =>
    rw [hz.below ha (by omega),h.zero,mul_zero]
    simp [mass,weighted]
  | succ m ih =>
    rw [constant]
    split
    · rename_i hlt
      rw [hz.below ha hlt,h.zero,mul_zero]
      simp [mass,weighted]
    rename_i hge
    exact h.step (constant_nonneg h.L_nonneg first m) (fun w hw => ih hw) (by omega) hz

end PhasePrices.Merge
