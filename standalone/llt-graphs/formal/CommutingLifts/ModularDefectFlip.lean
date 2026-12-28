module
public import CommutingLifts.ModularDefectBoard

/-!
# Swapping the two letters and the two variables at an arbitrary inventory
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V L K : Type*} [LinearOrder V] [Field K]
    (A : Stock V L)

variable (a b : V)

theorem interchange (f : Pol V K) :
    root K a b ∣ f - MvPolynomial.rename (swap a b) f := by
  induction f using MvPolynomial.induction_on with
  | C x => simp
  | add f g hf hg =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul,rename_X]
    have hx : root K a b ∣ X i - X (swap a b i) := by
      by_cases h : i = a
      · rw [h,swap_apply_left,← neg_sub, dvd_neg]
        exact dvd_refl _
      by_cases k : i = b
      · rw [k,swap_apply_right]
        exact dvd_refl _
      rw [swap_apply_of_ne_of_ne h k,sub_self]
      exact dvd_zero _
    have h := dvd_add (dvd_mul_of_dvd_left hf (X i))
      (dvd_mul_of_dvd_right hx (MvPolynomial.rename (swap a b) f))
    rwa [sub_mul,mul_sub,sub_add_sub_cancel] at h

def twist (K : Type*) [Field K] :
    (A.Word → Pol V K) →+ (A.Word → Pol V K) where
  toFun f w := MvPolynomial.rename (swap a b) (f (A.act w (swap a b)))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem twist_smul (r : Pol V K) (f : A.Word → Pol V K) :
    twist A a b K (r • f) = MvPolynomial.rename (swap a b) r • twist A a b K f :=
  funext fun w => map_mul (MvPolynomial.rename (swap a b)) r (f (A.act w (swap a b)))

theorem twice (f : A.Word → Pol V K) : twist A a b K (twist A a b K f) = f := by
  funext w
  change MvPolynomial.rename _ (MvPolynomial.rename _ (f _)) = _
  rw [rename_rename,A.twice]
  have e : (swap a b : V → V) ∘ (swap a b : V → V) = id :=
    funext fun i => swap_apply_self _ _ _
  rw [e,rename_id_apply]

theorem conjugate {i j : V} {f : A.Word → Pol V K}
    (hf : f ∈ pair A K i j 1) :
    twist A a b K f ∈ pair A K (swap a b i) (swap a b j) 1 := by
  intro w
  have h := map_dvd (MvPolynomial.rename (swap a b)) (hf (A.act w (swap a b)))
  rw [map_pow,root,map_sub,rename_X,rename_X,map_sub,← A.act_mul,
    Equiv.mul_swap_eq_swap_mul,A.act_mul] at h
  exact h

/-- The quotient is fixed by the *combined* involution. This both divides
the old test and restores the congruence along the exchanged pair. -/
theorem quotient (hab : a < b) {f : A.Word → Pol V K}
    (hf : f ∈ pair A K a b 1) :
    ∃ w ∈ pair A K a b 1, root K a b • w = f - twist A a b K f := by
  have h (u : A.Word) : root K a b ∣ (f - twist A a b K f) u := by
    have e := hf u
    rw [pow_one] at e
    have g := dvd_add e (interchange a b (f (A.act u (swap a b))))
    rw [sub_add_sub_cancel] at g
    exact g
  choose w hw using h
  have e : root K a b • w = f - twist A a b K f := funext fun i => (hw i).symm
  have ht : twist A a b K w = w := by
    have p := congrArg (twist A a b K) e
    rw [twist_smul,map_sub,twice,show MvPolynomial.rename (swap a b) (root K a b) =
        -root K a b by simp [root],neg_smul,← neg_sub,← e,neg_inj] at p
    exact funext fun i => mul_left_cancel₀ (root_ne hab) (congrFun p i)
  refine ⟨w,?_,e⟩
  intro u
  rw [pow_one]
  have eq : MvPolynomial.rename (swap a b) (w (A.act u (swap a b))) = w u :=
    congrFun ht u
  rw [← eq,← neg_sub,dvd_neg]
  exact interchange _ _ _

end Board

end ModularDefect

end
end CommutingLifts
