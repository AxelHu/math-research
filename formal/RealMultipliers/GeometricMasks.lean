import RealMultipliers.Masks
import Mathlib.Algebra.Ring.GeomSum

/-! The two powers at an active position always have total exponent ℓ.
Sparse masks give the same gain per selected bit. -/

noncomputable section
namespace RealMultipliers.Masks
open Finset
variable {r b c : ℝ} {ℓ : ℕ} {S : Finset ℕ}

def leftWeight (b r : ℝ) (ℓ : ℕ) (S : Finset ℕ) (i : S) := b * r^(ℓ-i.val)
def rightWeight (c r : ℝ) (S : Finset ℕ) (i : S) := c * r^i.val

theorem thin_sum (hr : 0 < r) (f : S → ℕ) (hf : Function.Injective f)
    (hb : ∀ i, f i < ℓ) :
    (∑ i : S, r^(f i)) ≤ ∑ n ∈ range ℓ, r^n := by
  have hs : univ.image f ⊆ range ℓ := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (hb i)
  have e := sum_le_sum_of_subset_of_nonneg (f := fun n => r^n) hs
    (fun _ _ _ => by positivity)
  rwa [sum_image hf.injOn] at e

theorem left_bound (hr : 0 < r) (hb : 0 < b) (hb' : b ≤ 1-r)
    (hS : ∀ i : S, i.val < ℓ) :
    b + (∑ i, leftWeight b r ℓ S i) ≤ 1 := by
  let f : S → ℕ := fun i => ℓ-1-i.val
  have hf : Function.Injective f := by
    intro i j he
    have hi := hS i
    have hj := hS j
    unfold f at he
    exact Subtype.ext (by omega)
  have hl : ∀ i : S, f i < ℓ := fun i => by unfold f; specialize hS i; omega
  have hp : (∑ i : S, leftWeight b r ℓ S i) = b * r * (∑ i : S, r^(f i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hi := hS i
    rw [leftWeight, show ℓ-i.val = f i+1 by unfold f; omega, pow_succ']
    ring
  rw [hp]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (thin_sum hr f hf hl)
    (mul_pos hb hr).le)).trans
  have hm : (1-r) * (∑ i ∈ range ℓ, r^i) ≤ 1 := by
    rw [mul_comm, geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have hsum : 0 ≤ ∑ i ∈ range ℓ, r^i := sum_nonneg fun _ _ => by positivity
  have hpart := (mul_le_mul_of_nonneg_right hb' hsum).trans hm
  linarith [mul_le_mul_of_nonneg_left hpart hr.le]

theorem right_bound (hr : 0 < r) (hc : 0 < c) (hc' : c ≤ 1-r)
    (hS : ∀ i : S, i.val < ℓ) :
    (∑ i, rightWeight c r S i) ≤ 1 := by
  unfold rightWeight
  rw [← mul_sum]
  have h := thin_sum hr (fun i : S => i.val) Subtype.val_injective hS
  apply (mul_le_mul_of_nonneg_left h hc.le).trans
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hc' (sum_nonneg fun _ _ => by positivity)).trans
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

def gain (r b c : ℝ) (ℓ : ℕ) (S : Finset ℕ) : ℝ :=
  let H := observable r b c (leftWeight b r ℓ S) (rightWeight c r S)
  (∑ t, H t (fun i => !(t i))) - ∑ t, H t t

theorem gain_lower (hr : 0 < r) (hs : r < 1) (hb : 0 < b) (hb' : b ≤ 1-r)
    (hc : 0 < c) (hc' : c ≤ 1-r) (hS : ∀ i : S, i.val < ℓ) :
    (2 : ℝ)^S.card * S.card * (b*(1-r)*c/16) * (b*c*r^(ℓ+2)) ≤ gain r b c ℓ S := by
  have h := joint_lower hr hs hb hc hc'
    (fun i => show 0 ≤ leftWeight b r ℓ S i by unfold leftWeight; positivity)
    (fun i => show 0 ≤ rightWeight c r S i by unfold rightWeight; positivity)
    (left_bound hr hb hb' hS) (right_bound hr hc hc' hS)
  have he : ∀ i : S, r^2 * leftWeight b r ℓ S i * rightWeight c r S i =
      b*c*r^(ℓ+2) := by
    intro i
    rw [leftWeight, rightWeight, show ℓ+2 = (ℓ-i.val)+i.val+2 by specialize hS i; omega,
      pow_add, pow_add]
    ring
  simp only [he, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at h
  unfold gain
  linarith

end RealMultipliers.Masks
