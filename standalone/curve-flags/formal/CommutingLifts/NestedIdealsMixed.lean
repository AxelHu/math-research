module

public import CommutingLifts.NestedIdealsSwitch

/-!
# The mixed-difference test of arbitrary order

The alternating powerset sum is the actual difference in Section 2.
Peeling off a slot amounts to a difference of two partial evaluations
of the *same* polynomial. The coefficient-ideal order goes up before
any remaining slots are evaluated.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

variable {σ : Type*}

def mixed (i j : ι) (w : σ → ι) (S : Finset σ) (v : (σ → ι) → XYRing ι R) :=
  ∑ T ∈ S.powerset, (-1 : XYRing ι R) ^ T.card * v (switched i j w T)

private theorem step_sign {A : Type*} [CommRing A] (x y z : A) :
    x * y + x * (-1) * z = x * (y - z) := by
  rw [mul_neg_one,neg_mul,mul_sub,sub_eq_add_neg]

theorem peel (i j : ι) (w : σ → ι) {s : σ} {S : Finset σ} (hs : s ∉ S)
    (P : Selected σ ι R) :
    mixed i j w (insert s S) (fun v => specialize v P) =
      mixed i j w S (fun v => specialize v
        (freeze s (w s) P - freeze s (Equiv.swap i j (w s)) P)) := by
  rw [mixed,mixed,sum_powerset_insert hs,← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have ht : s ∉ T := fun h => hs (mem_powerset.mp hT h)
  have ha := evaluate_freeze (switched i j w T) (switched i j w T) s (w s)
    (by rw [switched,ite_eq_right ht]) (fun _ _ => rfl) P
  have hb := evaluate_freeze (switched i j w T) (switched i j w (insert s T))
    s (Equiv.swap i j (w s)) (by simp [switched])
    (fun t h => by simp [switched,h]) P
  rw [map_sub,ha,hb,card_insert_of_notMem ht,pow_succ]
  exact step_sign (A := XYRing ι R) _ _ _

theorem mixed_order (i j : ι) (w : σ → ι) (S : Finset σ) {h : ℕ}
    {P : Selected σ ι R} (hp : P ∈ Ideal.map C (pairIdeal i j R ^ h)) :
    mixed i j w S (fun v => specialize v P) ∈ pairIdeal i j R ^ (h + S.card) := by
  induction S using Finset.induction_on generalizing h P with
  | empty =>
    have he : switched i j w ∅ = w := by funext s; simp [switched]
    simpa [mixed,he] using specialize_mem hp w
  | @insert s S hs ih =>
    rw [peel i j w hs,card_insert_of_notMem hs,
      show h + (S.card + 1) = (h+1) + S.card by omega]
    exact ih (freeze_improves s i j (w s) hp)

end
end CommutingLifts.NestedIdeals
