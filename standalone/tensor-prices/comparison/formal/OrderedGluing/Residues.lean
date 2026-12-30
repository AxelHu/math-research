module

public import OrderedGluing.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Counting the carry in a cyclic translation

The alphabet may have any positive order. Translating by r produces
exactly r carries on the standard system of representatives.
-/

noncomputable section
namespace OrderedPhases.Power.Residues

variable {n : ℕ} [NeZero n]

def uniform (n : ℕ) [NeZero n] : Law (ZMod n) where
  mass _ := 1/n
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast NeZero.ne n)

theorem representatives {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    ∑ x : ZMod n, f x.val = ∑ i ∈ Finset.range n, f i := by
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ he => ZMod.val_injective n he) ?_ (fun _ _ => rfl)
  intro i hi
  exact ⟨i, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩

theorem carry_count (r : ZMod n) (w : ℂ) :
    (∑ x : ZMod n, if x.val < n-r.val then w else 1) =
      ((n : ℂ) - r.val) * w + r.val := by
  rw [representatives (n := n) (fun i => if i < n-r.val then w else 1)]
  have h := Finset.sum_range_add (fun i => if i < n-r.val then w else (1:ℂ))
    (n-r.val) r.val
  rw [Nat.sub_add_cancel (ZMod.val_lt r).le] at h
  have h₁ : (∑ i ∈ Finset.range (n-r.val), if i < n-r.val then w else 1) =
      ∑ _ ∈ Finset.range (n-r.val), w :=
    Finset.sum_congr rfl (fun _ hi => ite_eq_left (Finset.mem_range.mp hi))
  have h₂ : (∑ i ∈ Finset.range r.val, if n-r.val+i < n-r.val then w else 1) =
      ∑ _ ∈ Finset.range r.val, (1 : ℂ) :=
    Finset.sum_congr rfl (fun _ _ => ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)))
  rw [h, h₁, h₂]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub (ZMod.val_lt r).le]

private theorem first_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ)) = m*(m-1:ℝ)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem second_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℝ)*(m-i:ℝ)) = m*((m:ℝ)^2-1)/6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have he (i : ℕ) : (i:ℝ)*(m+1-i:ℝ) = (i:ℝ)*(m-i:ℝ) + i := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, ih, first_sum]
    ring

theorem cyclic_sum (u : ZMod n) :
    (∑ v : ZMod n, ((u-v).val : ℝ)*(n-(u-v).val:ℝ)) = n*((n:ℝ)^2-1)/6 := by
  have h := representatives (n := n) (fun i => (i:ℝ)*(n-i:ℝ))
  rw [second_sum] at h
  refine Eq.trans ?_ h
  exact Fintype.sum_equiv (Equiv.subLeft u) _ _ (fun _ => rfl)

end OrderedPhases.Power.Residues
