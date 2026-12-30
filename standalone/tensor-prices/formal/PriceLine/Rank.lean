module

public import PriceLine.Blocks
public import PriceLine.Crossing

/-!
# Arbitrary nonzero phases on intersecting supports

When one projection is injective, every coefficient factors over
that side alone. This gives the unphased rank for arbitrary nonzero
amplitudes, without any assumption of linear or quadratic phases.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Function

variable {C A B K : Type*} [Group C] [Group A] [Group B] [Field K]

/-- A matrix with the given coefficients on feasible pairs and zero
entries elsewhere. The normalization may be included in the coefficients. -/
structure Realizes (p : C →* A) (s : C →* B) (φ : C → K) (M : Matrix A B K) : Prop where
  on_word : ∀ x, M (p x) (s x) = φ x
  support : ∀ a b, M a b ≠ 0 → ∃ x, p x = a ∧ s x = b

variable [Finite B] {p : C →* A} {s : C →* B} {φ : C → K} {M : Matrix A B K}

theorem Cut.rank_of_factors (h : Cut p s) (hm : Realizes p s φ M)
    {f : A → K} {g : B → K} (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0)
    (hφ : ∀ x, φ x = f (p x) * g (s x)) :
    M.rank * Nat.card C = Nat.card A * Nat.card B := by
  have he : M.rank = Nat.card (Blocks p s) := by
    refine block_rank M h.row_surjective
      (show Surjective (columnClass p s) from QuotientGroup.mk_surjective) hf hg ?_ ?_
    · intro a b he
      obtain ⟨x,rfl,rfl⟩ := (h.feasible a b).mp he
      exact (hm.on_word x).trans (hφ x)
    intro a b he
    by_contra hn
    exact he ((h.feasible a b).mpr (hm.support a b hn))
  rw [he,h.card_blocks]

theorem Cut.unphased (h : Cut p s) {c : K} (hc : c ≠ 0)
    (hm : Realizes p s (fun _ => c) M) :
    M.rank * Nat.card C = Nat.card A * Nat.card B :=
  h.rank_of_factors hm (fun _ => hc) (fun _ => one_ne_zero) (fun _ => (mul_one c).symm)

theorem Cut.phased (h : Cut p s) (hi : Injective p ∨ Injective s)
    (hm : Realizes p s φ M) (hφ : ∀ x, φ x ≠ 0) :
    M.rank * Nat.card C = Nat.card A * Nat.card B := by
  rcases hi with hi | hi
  · refine h.rank_of_factors hm (f := fun a => φ (surjInv h.left a)) (g := fun _ => 1)
      (fun _ => hφ _) (fun _ => one_ne_zero) (fun x => ?_)
    rw [mul_one,hi (rightInverse_surjInv h.left (p x))]
  refine h.rank_of_factors hm (f := fun _ => 1) (g := fun b => φ (surjInv h.right b))
    (fun _ => one_ne_zero) (fun _ => hφ _) (fun x => ?_)
  rw [one_mul,hi (rightInverse_surjInv h.right (s x))]

section Front

variable {n : ℕ} {E : Fin n → Type*} [∀ i, Group (E i)] (l : ∀ i, C →* E i)

def Intersecting : Prop :=
  ∀ x y : C, x ≠ 1 → y ≠ 1 → ∃ i, l i x ≠ 1 ∧ l i y ≠ 1

abbrev left (k : ℕ) := (front l k).rangeRestrict
abbrev right (k : ℕ) := (front (Line.backward l) (n-k)).rangeRestrict

theorem left_eq {k : ℕ} {x y : C} (he : left l k x = left l k y) (i : Fin n)
    (hi : i.val < k) : l i x = l i y :=
  (front_eq l k x y).mp (congrArg Subtype.val he) i hi

theorem right_eq {k : ℕ} {x y : C} (he : right l k x = right l k y) (i : Fin n)
    (hi : k ≤ i.val) : l i x = l i y := by
  have hr : i.rev.val < n-k := by rw [Fin.val_rev]; omega
  have hh : l i.rev.rev x = l i.rev.rev y :=
    (front_eq (Line.backward l) (n-k) x y).mp (congrArg Subtype.val he) i.rev hr
  rw [Fin.rev_rev] at hh
  exact hh

variable {l}

theorem Separates.cut (h : Separates l) (k : ℕ) : Cut (left l k) (right l k) where
  left := MonoidHom.rangeRestrict_surjective _
  right := MonoidHom.rangeRestrict_surjective _
  joint x y hp hs := h x y fun i =>
    (lt_or_ge i.val k).elim (left_eq l hp i) (right_eq l hs i)

theorem Intersecting.injective (h : Intersecting l) (k : ℕ) :
    Injective (left l k) ∨ Injective (right l k) := by
  by_contra! hn
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hn.1
  obtain ⟨u,v,huv,hu⟩ := Function.not_injective_iff.mp hn.2
  obtain ⟨i,hi,hj⟩ := h (x⁻¹*y) (u⁻¹*v) (mt inv_mul_eq_one.mp hne) (mt inv_mul_eq_one.mp hu)
  rcases lt_or_ge i.val k with ht | ht
  · exact hi (by rw [map_mul,map_inv,left_eq l hxy i ht,inv_mul_cancel])
  exact hj (by rw [map_mul,map_inv,right_eq l huv i ht,inv_mul_cancel])

variable [Finite C] [∀ i, Finite (E i)] {k : ℕ}
variable {N : Matrix (front l k).range (front (Line.backward l) (n-k)).range K}

omit [∀ i, Finite (E i)] in
theorem cutSize_of_rank
    (h : N.rank * Nat.card C =
      Nat.card (front l k).range * Nat.card (front (Line.backward l) (n-k)).range) :
    cutSize l k = (N.rank : ℝ) := by
  rw [cutSize,← Nat.cast_mul,← h,Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem Separates.unphased_rank (h : Separates l) {c : K} (hc : c ≠ 0)
    (hn : Realizes (left l k) (right l k) (fun _ => c) N) :
    cutSize l k = (N.rank : ℝ) :=
  cutSize_of_rank ((h.cut k).unphased hc hn)

theorem Separates.phased_rank (h : Separates l) (hi : Intersecting l)
    (hn : Realizes (left l k) (right l k) φ N) (hφ : ∀ x, φ x ≠ 0) :
    cutSize l k = (N.rank : ℝ) :=
  cutSize_of_rank ((h.cut k).phased (hi.injective k) hn hφ)

end Front

end PhasePrices.Line
