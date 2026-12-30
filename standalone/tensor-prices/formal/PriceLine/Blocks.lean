module

public import PriceLine.Digits
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of a group-code cut

The two alphabets in this file are the reachable row and column labels.
The feasibility relation is equality of two maps into the same coset
space. Every block has rank one when the coefficients factor over the
two sides. The lower bound uses an actual diagonal submatrix.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Function Finset
open scoped QuotientGroup

variable {A B I K : Type*} [Field K]

theorem block_rank [Finite I] [Finite B] (M : Matrix A B K)
    {r : A → I} {c : B → I} (hr : Surjective r) (hc : Surjective c)
    {f : A → K} {g : B → K} (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0)
    (hon : ∀ a b, r a = c b → M a b = f a * g b)
    (hoff : ∀ a b, r a ≠ c b → M a b = 0) : M.rank = Nat.card I := by
  classical
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · let L := Matrix.of fun a i => if i = r a then f a else 0
    let R := Matrix.of fun i b => if i = c b then g b else 0
    have he : M = L * R := by
      ext a b
      rw [Matrix.mul_apply,sum_eq_single_of_mem (r a) (mem_univ _)]
      · by_cases hi : r a = c b
        · simp [L,R,hi,hon a b hi]
        simp [L,R,hi,hoff a b hi]
      intro i _ hi
      simp [L,hi]
    rw [he]
    exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  let d := fun i => f (surjInv hr i) * g (surjInv hc i)
  have hd (i) : d i ≠ 0 := mul_ne_zero (hf _) (hg _)
  have he : M.submatrix (surjInv hr) (surjInv hc) = Matrix.diagonal d := by
    ext i j
    rw [Matrix.submatrix_apply,Matrix.diagonal_apply]
    by_cases hi : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact hon _ _ ((rightInverse_surjInv hr i).trans (rightInverse_surjInv hc i).symm)
    rw [ite_eq_right hi,hoff]
    simpa only [rightInverse_surjInv hr i,rightInverse_surjInv hc j] using hi
  have hl := M.rank_submatrix_le (surjInv hr) (surjInv hc)
  rw [he,Matrix.rank_diagonal] at hl
  let e : I ≃ { i // d i ≠ 0 } :=
    ⟨fun i => ⟨i,hd i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e]
  exact hl

variable {C : Type*} [Group C] [Group A] [Group B]
variable (p : C →* A) (s : C →* B)

/-- A cut has surjective projections and distinguishes complete words. -/
structure Cut : Prop where
  left : Surjective p
  right : Surjective s
  joint : ∀ x y, p x = p y → s x = s y → x = y

abbrev Blocks := B ⧸ alphabet p s

def columnClass (b : B) : Blocks p s := QuotientGroup.mk b

variable {p s}

def Cut.rowClass (h : Cut p s) (a : A) : Blocks p s :=
  columnClass p s (s (surjInv h.left a))

theorem Cut.row_eq (h : Cut p s) (x : C) :
    h.rowClass (p x) = columnClass p s (s x) := by
  unfold rowClass columnClass
  refine QuotientGroup.eq.mpr (Subgroup.mem_map.mpr
    ⟨(surjInv h.left (p x))⁻¹ * x,MonoidHom.mem_ker.mpr ?_,by rw [map_mul,map_inv]⟩)
  rw [map_mul,map_inv,rightInverse_surjInv h.left,inv_mul_cancel]

theorem Cut.row_surjective (h : Cut p s) : Surjective h.rowClass := by
  intro i
  obtain ⟨b,rfl⟩ := (show Surjective (columnClass p s) from QuotientGroup.mk_surjective) i
  obtain ⟨x,rfl⟩ := h.right b
  exact ⟨p x,h.row_eq x⟩

theorem Cut.feasible (h : Cut p s) (a : A) (b : B) :
    h.rowClass a = columnClass p s b ↔ ∃ x, p x = a ∧ s x = b := by
  constructor
  · intro he
    let u := surjInv h.left a
    have hk : (s u)⁻¹ * b ∈ alphabet p s := QuotientGroup.eq.mp he
    obtain ⟨x,hx,hb⟩ := Subgroup.mem_map.mp hk
    refine ⟨u*x,?_,?_⟩
    · rw [map_mul,MonoidHom.mem_ker.mp hx,mul_one]
      exact rightInverse_surjInv h.left a
    rw [map_mul,hb,mul_inv_cancel_left]
  rintro ⟨x,rfl,rfl⟩
  exact h.row_eq x

theorem Cut.card_blocks (h : Cut p s) :
    Nat.card (Blocks p s) * Nat.card C = Nat.card A * Nat.card B := by
  have he : Nat.card C = Nat.card A * Nat.card (alphabet p s) := by
    have ha : Nat.card p.range = Nat.card A :=
      card_same_fibers p.rangeRestrict_surjective h.left (fun _ _ => Subtype.ext_iff)
    rw [← ha,← Nat.card_prod]
    apply card_same_fibers (surjective_id : Surjective (id : C → C)) (all_digits p s)
    intro x y
    rw [Prod.mk.injEq]
    constructor
    · intro hxy
      change x = y at hxy
      subst y
      exact ⟨rfl,rfl⟩
    rintro ⟨hp,hs⟩
    have hl : p x = p y := congrArg Subtype.val hp
    exact h.joint x y hl (letter_eq hl hs)
  rw [he,(alphabet p s).card_eq_card_quotient_mul_card_subgroup]
  change Nat.card (Blocks p s) * _ = Nat.card A * (Nat.card (Blocks p s) * _)
  ac_rfl

end PhasePrices.Line
