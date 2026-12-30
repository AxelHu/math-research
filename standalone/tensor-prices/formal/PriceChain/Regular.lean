module
public import PriceChain.Sum
public import PriceChain.Main

@[expose] public section

/-!
# Recovering the regular summand

For a regular chain the successor is unique, so evaluation at the
initial vector identifies the symmetric trajectory space with the
original module. This statement also applies to any number of
copies of a regular chain.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {A : Series K E} {B : Series K X} {P : End K E} {n : ℕ}

structure Regular (A : Series K E) (P : End K E) (n : ℕ) : Prop where
  symm : (A 0).IsSymm
  sep : ∀ x, (∀ y, A 0 x y = 0) → x = 0
  left : ∀ j x y, A j (P x) y = A (j+1) x y
  right : ∀ j x y, A j x (P y) = A (j+1) x y
  stop : ∀ j, n ≤ j → A j = 0

namespace Regular
variable (h : Regular A P n)

include h

lemma trajectory (x y : E) (j : ℕ) : A 0 ((P ^ j) x) y = A j x y := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ,mul_apply_eq_comp,ih,h.left]

lemma terminated (x : E) (j : ℕ) (hj : n ≤ j) : (P ^ j) x = 0 := by
  apply h.sep
  intro y
  rw [h.trajectory,h.stop j hj]
  rfl

lemma exists_path (x : E) : (fun j => (P ^ j) x) ∈ active (A 0) (A 1) n := by
  refine ⟨⟨fun j hj => h.terminated x j hj,fun j z => ?_⟩,fun y _ => h.symm.eq _ _⟩
  rw [pow_succ',mul_apply_eq_comp,h.left,h.right]
  exact ⟨rfl,rfl⟩

lemma unique {x : ℕ → E} (hx : Path (A 0) (A 1) n x) (j : ℕ) :
    x j = (P ^ j) (x 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,← ih]
    apply sub_eq_zero.mp
    apply h.sep
    intro y
    rw [map_sub,LinearMap.sub_apply,h.left,← (hx.step j y).1,sub_self]

theorem recover : Equivalent A (moments (A 0) (A 1) n) := by
  let f : E ≃ₗ[K] active (A 0) (A 1) n :=
    { toFun := fun x => ⟨_,h.exists_path x⟩
      invFun := fun u => u.val 0
      left_inv := fun _ => rfl
      right_inv := fun u => Subtype.ext (funext fun j => (h.unique u.property.1 j).symm)
      map_add' := fun x y => Subtype.ext (funext fun j => map_add (P ^ j) x y)
      map_smul' := fun a x => Subtype.ext (funext fun j => map_smul (P ^ j) a x) }
  exact ⟨f,fun j x y => h.trajectory x y j⟩

theorem joined (C D : Form K X) :
    Equivalent (join A (moments C D n)) (moments (block (A 0) C) (block (A 1) D) n) :=
  (h.recover.join_right _).trans (extract_join ..).symm

end Regular

theorem extract_pencil {Q : End K E} {T : Series K E}
    (h : Regular A P n) (g : Regular T Q n)
    {C D : Form K X} {G H : Form K Y}
    (he : Congruent (block (A 0) C) (block (A 1) D)
      (block (T 0) G) (block (T 1) H)) :
    Equivalent (join A (moments C D n)) (join T (moments G H n)) :=
  ((h.joined C D).trans (he.extract n)).trans (g.joined G H).symm

lemma Regular.symm_at (r : Regular A P n) (j : ℕ) : (A j).IsSymm := by
  induction j with
  | zero => exact r.symm
  | succ j ih =>
    constructor
    intro x y
    rw [← r.left,ih.eq,r.right]

lemma base_stop (j : ℕ) (hj : n ≤ j) : base K n j = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [base,LinearMap.mk₂_apply,LinearMap.zero_apply]
  apply sum_eq_zero
  intro i _
  exact sum_eq_zero fun l _ => ite_eq_right (by omega)

theorem base_regular (K : Type*) [Field K] (n : ℕ) :
    Regular (base K n) (shift K n) n where
  symm := base_symm 0
  sep x h := by
    funext i
    let j : Fin n := ⟨n-1-i.val,by omega⟩
    exact (base_test 0 i j (by unfold j; dsimp; omega) x).symm.trans (h _)
  left := shift_base
  right := base_shift
  stop := base_stop

theorem twist_regular (K : Type*) [Field K] (n : ℕ) :
    Regular (twist K n) (shift K n) n where
  symm := ⟨fun x y => congrArg₂ (· + ·) ((base_symm 0).eq x y) ((base_symm 1).eq x y)⟩
  sep x h := by
    have he : x + shift K n x = 0 := by
      apply (base_regular K n).sep
      intro y
      rw [map_add,LinearMap.add_apply,shift_base]
      exact h y
    have hh (i : ℕ) (hi : n ≤ i) : x = 0 := by
      have hzero := (base_regular K n).terminated x i hi
      clear hi
      induction i with
      | zero => exact hzero
      | succ i ih =>
        rw [pow_succ,mul_apply_eq_comp] at hzero
        have hs := congrArg (⇑(shift K n ^ i)) he
        rw [map_add,hzero,add_zero,map_zero] at hs
        exact ih hs
    exact hh n le_rfl
  left j x y := by simp only [twist,LinearMap.add_apply,shift_base]
  right j x y := by simp only [twist,LinearMap.add_apply,base_shift]
  stop j hj := by rw [twist,base_stop j hj,base_stop (j+1) (by omega),add_zero]

end
end PhasePrices.Chain
