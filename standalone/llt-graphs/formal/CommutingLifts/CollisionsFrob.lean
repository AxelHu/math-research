module
public import CommutingLifts.CollisionsThrough
public import CommutingLifts.CollisionsSeparate

/-!
# Actual Schur coefficients of each block product give the equivariant filtration dimensions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical
namespace Regular

variable {K V W T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W]


variable [LinearOrder T] [LinearOrder C] [Fintype T] [Fintype C]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (hc : Function.Injective D.c)
    (π : Part s) (u : T → K) (n : ℕ)


open Polynomial Cumulative Cumulants.Alternant

variable {m : ℕ}

/-- The actual product of the shifted LLT polynomials for the blocks. -/
def character (m : ℕ) := Alternant.enumerate (fun w : V → Fin m => D.value π w)

theorem product (m : ℕ) :
    character D π m = ∏ j : Quotient π, D.llt (D.inBlock π j) m := (D.products π m).symm

theorem collect_value (w : V → Fin m) :
    collect (D.value π) w = ∑ i : g.Tableau (inventory w), (X : ℤ[X]) ^ D.w (inventory w) π i := by
  trans ∑ x : (inventory w).Word, D.value π ((inventory w).read x)
  · exact sum_congr (univ_eq _ _) fun _ _ => rfl
  unfold Grid.Setting.value
  rw [← sum_filter]
  trans ∑ i : g.Tableau (inventory w), (X : ℤ[X]) ^ D.total π ((inventory w).read i.val)
  · exact sum_subtype (p := fun x => g.Valid ((inventory w).read x)) _
      (fun x => mem_filter.trans (and_iff_right (mem_univ _)))
      (fun x => (X : ℤ[X])^(D.total π ((inventory w).read x)))
  simp only [Grid.Setting.total,Grid.Setting.w,Grid.exponent,g.inv_eq]

variable [CharZero K]

theorem inventory (hu : Bridge.RegularAt D u π) (w : V → Fin m) :
    through n (collect (D.value π) w) = Alternant.rank (fiber D hc π u n) w := by
  rw [collect_value,map_sum,Alternant.rank,young_rank D hc π u n w hu,Fintype.card_subtype]
  simp_rw [through_pow]
  exact sum_boole _ _

/-- No choice of geometric lifts occurs in the equality. -/
theorem schur (hu : Bridge.RegularAt D u π) (a : Fin m → ℕ) :
    through n (schurCoeff a (character D π m)) = Types.score (fiber D hc π u n) a := by
  rw [character,coefficient,map_extract]
  exact congrArg (Alternant.extract a) (funext (inventory D hc π u n hu))

include hc u in
theorem symmetric (hu : Bridge.RegularAt D u π) (m : ℕ) : Alternant.Symmetric (character D π m) := by
  apply Alternant.symmetric
  intro σ w
  apply through_ext
  intro k
  rw [inventory D hc π u k hu,inventory D hc π u k hu,Types.rank_relabel]

theorem value_one (hu : Bridge.RegularAt D u π) (a : Fin m → ℕ) :
    (schurCoeff a (character D π m)).eval 1 = Types.score (fiber D hc ⊥ u 0) a := by
  obtain ⟨k,hk⟩ := Bridge.eventually_full D (standard V) hc hu
  let r := schurCoeff a (character D π m)
  let d := max k r.natDegree
  rw [← through_stable _ (show r.natDegree ≤ d from le_max_right _ _),schur D hc π u d hu]
  have he : piece D π u d = piece D ⊥ u 0 := hk d (le_max_left _ _)
  have transport {S R : Submodule K (Std V → K)} (h : S = R) (hs : Invariant S)
      (hr : Invariant R) : Types.score (act hs) a = Types.score (act hr) a := by
    subst R
    rfl
  exact transport he _ _

end Regular

end Collisions

end
end CommutingLifts
