module
public import CommutingLifts.CollisionsRowFills

/-!
# Binary monomial coefficients of the two-row LLT polynomial
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical
universe u

namespace Rows
open Split Bridge

attribute [local instance high] regionEq

variable {V T : Type u} {C : Type*} [LinearOrder V] [LinearOrder T] [LinearOrder C]
    [Fintype V] [Fintype T] [Fintype C] {g : Grid V C T} {i : T} {s m n a b j : ℕ}

variable (H : Horizontal g) (d : Edge T)

namespace Pair


variable (D : g.Setting s)

theorem score_eq (hj : j ≤ cap H d) (u : Fin (j+1)) :
    D.count (fill H d j u) =
      score (L H d).start (R H d).start (L H d).len (R H d).len u (j-u.val) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hj
  rw [two_diagonals H d,left_fill,right_fill,common_count _ _ (by omega) (by omega),
    common_count _ _ (by omega) (by omega)]
  rfl

omit [Fintype C] [Fintype T] in
theorem freq2 (z : Fin 2 → ℕ) (hz : z 0 + z 1 = degree H d) (w : Cell g d → Fin 2) :
    expVec z = expVec (freq w) ↔ freq w 1 = z 1 := by
  constructor
  · exact fun h => (congrFun (Finsupp.equivFunOnFinite.symm.injective h) 1).symm
  intro h
  have he := Alternant.mass w
  rw [Fin.sum_univ_two,card H d] at he
  exact congrArg expVec (funext (Fin.forall_fin_two.mpr ⟨by omega,h.symm⟩))

theorem collect2 (z : Fin 2 → ℕ) (hz : z 0 + z 1 = degree H d) :
    (D.llt (pair d) 2).coeff (expVec z) =
      ∑ w : Cell g d → Fin 2 with proper g d (z 1) w, (X : ℤ[X]) ^ D.count w := by
  rw [Grid.Setting.llt,enumerate,MvPolynomial.coeff_sum,sum_filter]
  refine sum_congr (univ_eq _ _) fun w _ => ?_
  rw [MvPolynomial.coeff_monomial,Grid.Setting.term,proper]
  have h := freq2 H d z hz w
  split_ifs <;> first | rfl | tauto

theorem binary_coefficient (z : Fin 2 → ℕ) (hz : z 0 + z 1 = degree H d)
    (hj : z 1 ≤ cap H d) :
    (D.llt (pair d) 2).coeff (expVec z) =
      ∑ i ∈ range (z 1+1), X ^ min (mass H d) i := by
  rw [collect2 H d D z hz,mass,← frequency _ _ hj]
  symm
  apply sum_bij (fun u : Fin (z 1 + 1) => fun _ => fill H d (z 1) u.val)
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,fill_ok H d hj u⟩
  · exact fun _ _ _ _ => recover H d hj
  · intro w hw
    obtain ⟨u,rfl⟩ := every H d w (mem_filter.mp hw).2
    exact ⟨u,mem_univ _,rfl⟩
  intro u _
  rw [score_eq H d D hj]

end Pair
end Rows

end Collisions

end
end CommutingLifts
