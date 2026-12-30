module

public import PriceGrid.Orders

/-!
# Traditional dual subgroup coordinates

Here the syndrome labels are identified explicitly with cosets of the
annihilator for the cyclic product pairing. In these coordinates the
opposite innovation group is the annihilator of the forward innovation
group. This identifies the subgroup involved in the transversal theorem.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

theorem reverseNat_zero (p a : ℕ) : reverseNat p a 0 = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [reverseNat,ih]

@[simp] theorem rev_zero {p a : ℕ} [Fact p.Prime] :
    rev (0 : ZMod (p^a)) = 0 := by simp [rev,reverseNat_zero]

variable {I : Type} {G : I → Type} [∀ i, AddCommGroup (G i)]
variable (F : ∀ i, Factors (G i))

abbrev Alphabet := (j : Fine F) → Letter F j

def reverseWord (x : Alphabet F) : Alphabet F := fun j => rev (x j)

theorem reverseWord_bijective : Function.Bijective (reverseWord F) :=
  Function.Bijective.piMap (f := fun _ => rev) (fun _ => rev_bijective)

@[simp] theorem reverseWord_zero : reverseWord F 0 = 0 := by
  funext j
  exact rev_zero

variable [Fintype I] (B : AddSubgroup (Alphabet F))

def pairing (x y : Alphabet F) : ℂ := ∏ j, ZMod.stdAddChar (x j * y j)

@[simp] theorem pairing_zero (x : Alphabet F) : pairing F 0 x = 1 := by
  simp [pairing,AddChar.map_zero_eq_one]

theorem pairing_add (x y z : Alphabet F) :
    pairing F (x + y) z = pairing F x z * pairing F y z := by
  simp only [pairing, Pi.add_apply,add_mul,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem pairing_neg (x z : Alphabet F) :
    pairing F (-x) z = (pairing F x z)⁻¹ := by
  simp only [pairing, Pi.neg_apply,neg_mul,AddChar.map_neg_eq_inv,Finset.prod_inv_distrib]

theorem pairing_ne_zero (x z : Alphabet F) : pairing F x z ≠ 0 := by
  intro he
  have ht := pairing_add F x (-x) z
  simp [he] at ht

def dual : AddSubgroup (Alphabet F) where
  carrier := {x | ∀ c : B, pairing F x c.val = 1}
  zero_mem' := fun _ => pairing_zero _ _
  add_mem' := by
    intro x y hx hy c
    rw [pairing_add,hx c,hy c,one_mul]
  neg_mem' := by
    intro x hx c
    rw [pairing_neg,hx c,inv_one]

theorem syndrome_pair (x : Alphabet F) (c : B) :
    syndrome B (ports F) x c = pairing F (reverseWord F x) c.val := rfl

theorem syndrome_coset (x y : Alphabet F) :
    syndrome B (ports F) x = syndrome B (ports F) y ↔
      reverseWord F x - reverseWord F y ∈ dual F B := by
  change _ ↔ ∀ c : B, pairing F (reverseWord F x - reverseWord F y) c.val = 1
  simp only [sub_eq_add_neg,pairing_add,pairing_neg,← div_eq_mul_inv,
    div_eq_one_iff_eq (pairing_ne_zero _ _ _)]
  exact ⟨fun e c => congrArg (fun a : AddChar B ℂ => a c) e, fun e => AddChar.ext _ _ e⟩

theorem syndrome_dual (x : Alphabet F) :
    syndrome B (ports F) x = syndrome B (ports F) 0 ↔ reverseWord F x ∈ dual F B := by
  rw [syndrome_coset,reverseWord_zero,sub_zero]

theorem opposite_kernel (w : Fine F → ℝ) (hw : Function.Injective w) (j : Fine F) :
    kernelAt (dual F B) (-w) j = perpendicular (kernelAt B w j) := by
  ext v
  obtain ⟨a,rfl⟩ := rev_bijective.surjective v
  have hs := suffix_iff B w (ports F) hw 0 j a
  have he (k : Letter F j) :
      (ports F j).row a k = (ports F j).row 0 k ↔ rev a * k = 0 := by
    simp only [ports,cyclicPort,AddChar.mulShift_apply,
      ZMod.injective_stdAddChar.eq_iff,rev_zero,zero_mul]
  constructor
  · rintro ⟨⟨d,hd⟩,heq,hz⟩
    obtain ⟨y,rfl⟩ := reverseWord_bijective F |>.surjective d
    have hsy := (syndrome_dual F B y).mpr hd
    have hl (i : Fine F) (hi : w i < w j) : y i = 0 := by
      apply rev_bijective.injective
      rw [rev_zero]
      exact hz i (neg_lt_neg hi)
    have hj : y j = a := rev_bijective.injective heq
    exact fun k hk => (he k).mp (hs.mp ⟨y,hsy,hl,hj⟩ k hk)
  · intro hp
    obtain ⟨y,hy,hl,hj⟩ := hs.mpr fun k hk => (he k).mpr (hp k hk)
    refine ⟨⟨reverseWord F y,(syndrome_dual F B y).mp hy⟩,congrArg rev hj,?_⟩
    intro i hi
    change rev (y i) = 0
    rw [hl i (neg_lt_neg_iff.mp hi)]
    exact rev_zero


theorem fiber_digits (w : Fine F → ℝ) (hw : Function.Injective w) :
    Nat.card (dual F B) = Nat.card ((j : Fine F) → Digit B w j) := by
  let S := {x : Alphabet F // syndrome B (ports F) x = syndrome B (ports F) 0}
  let f : S → dual F B := fun x => ⟨reverseWord F x.val,(syndrome_dual F B x.val).mp x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext ((reverseWord_bijective F).injective (congrArg Subtype.val e))
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := (reverseWord_bijective F).surjective y
      exact ⟨⟨x,(syndrome_dual F B x).mpr hy⟩,rfl⟩
  rw [← Nat.card_eq_of_bijective f hf]
  apply Nat.card_eq_of_bijective (fun x : S => (router B w (ports F) x.val).2)
  constructor
  · intro x y e
    exact Subtype.ext (router_injective B w (ports F) hw (Prod.ext
      (x.property.trans y.property.symm) e))
  · intro d
    obtain ⟨x,hx⟩ := (router_bijective B w (ports F) hw).surjective
      (syndrome B (ports F) 0,d)
    exact ⟨⟨x,congrArg Prod.fst hx⟩,congrArg Prod.snd hx⟩

private theorem card_ratio {J : Type} [Fintype J] {A : J → Type}
    [∀ j, AddCommGroup (A j)] [∀ j, Fintype (A j)]
    (C : AddSubgroup ((j : J) → A j)) (P : ∀ j, Port (A j)) (w : J → ℝ)
    (hw : Function.Injective w) :
    Nat.card C * Nat.card ((j : J) → Digit C w j) = Nat.card ((j : J) → A j) := by
  simp only [Nat.card_eq_fintype_card,card_digits C w P hw]

theorem dual_count : Nat.card B * Nat.card (dual F B) = Nat.card (Alphabet F) := by
  have hu := order_injective (fun _ : Fine F => (0 : ℝ))
  rw [fiber_digits F B _ hu]
  exact card_ratio B (ports F) _ hu

theorem dual_size : Nat.card (dual F B) = alphabetIndex B := by
  simp only [alphabetIndex, ← Nat.card_eq_fintype_card, ← dual_count F B,
    Nat.mul_div_cancel_left _ Nat.card_pos]

theorem dual_dual : dual F (dual F B) = B := by
  symm
  apply AddSubgroup.eq_of_le_of_card_ge
  · intro x hx y
    have he := y.property (⟨x,hx⟩ : B)
    have hp : pairing F x y.val = pairing F y.val x := by
      unfold pairing
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_comm]
    exact hp.trans he
  · have he := (dual_count F (dual F B)).trans (dual_count F B).symm
    rw [mul_comm (Nat.card B)] at he
    exact (Nat.mul_left_cancel Nat.card_pos he).le
end PhasePrices.Grid
