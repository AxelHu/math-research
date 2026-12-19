import MovingExceptions.MonomialSystems
import Mathlib.Data.Sym.Card

/-! A quadratic monomial is an unordered pair of letters, allowing a
constant letter. Two constant letters give the constant term. -/
noncomputable section
namespace MovingExceptions.Quadratics
open Module Set
variable {I : Type*} [DecidableEq I] [Fintype I]

def counts (a : Sym2 (Option I)) (i : I) : Fin 3 :=
  let m := Sym2.equivMultiset _ a
  ⟨m.val.count (some i),lt_of_le_of_lt (Multiset.count_le_card _ _)
    (by rw [m.property]; decide)⟩

theorem counts_injective : Function.Injective (counts (I := I)) := by
  intro a b h
  let u := (Sym2.equivMultiset _ a).val
  let v := (Sym2.equivMultiset _ b).val
  have he (i : I) : u.count (some i) = v.count (some i) := congrArg Fin.val (congrFun h i)
  apply (Sym2.equivMultiset _).injective
  apply Subtype.ext
  apply Multiset.ext.mpr
  rintro (_|i)
  · have hu : (∑ j : Option I, u.count j) = 2 :=
      (Multiset.sum_count_eq_card (fun j _ => Finset.mem_univ j)).trans
        (Sym2.equivMultiset _ a).property
    have hv : (∑ j : Option I, v.count j) = 2 :=
      (Multiset.sum_count_eq_card (fun j _ => Finset.mem_univ j)).trans
        (Sym2.equivMultiset _ b).property
    rw [Fintype.sum_option] at hu hv
    simp only [he] at hu
    exact Nat.add_right_cancel (hu.trans hv.symm)
  · exact he i

theorem independent : LinearIndependent ℝ (mon (counts (I := I))) :=
  mon_independent _ counts_injective

def letter (x : I → ℝ) : Option I → ℝ
  | none => 1
  | some i => x i

theorem select (x : I → ℝ) (a : Option I) :
    (∏ i, x i ^ (if some i = a then 1 else 0 : ℕ)) = letter x a := by
  cases a with
  | none => simp [letter]
  | some i =>
    simp only [Option.some.injEq,apply_ite,pow_one,pow_zero]
    simp [letter]

theorem mon_pair (a b : Option I) (x : I → ℝ) :
    mon counts s(a,b) x = letter x a * letter x b := by
  unfold mon
  have he (i : I) : (counts s(a,b) i).val =
      (if some i = a then 1 else 0) + (if some i = b then 1 else 0) := by
    change Multiset.count (some i) (a ::ₘ b ::ₘ 0) = _
    rw [Multiset.count_cons,Multiset.count_cons]
    simp [add_comm]
  simp only [he,pow_add,Finset.prod_mul_distrib,select]

end MovingExceptions.Quadratics
