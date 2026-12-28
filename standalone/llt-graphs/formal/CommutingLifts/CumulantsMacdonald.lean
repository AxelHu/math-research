module
public import CommutingLifts.CumulantsLLTSchur
public import CommutingLifts.CumulantsHHL

/-!
# The modified Macdonald cumulant in the HHL convention, in ℕ[q,t]
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

open Polynomial
attribute [local instance] ChainWeight.partType
variable [LinearOrder T] [Fintype T] [Fintype L] {s : ℕ}

open Alternant
variable {n : ℕ} {a : Fin n → ℕ} (c : T → Clr s)

theorem selected (P : Mask h → Prop) :
    Alternant.extract a (fun u => hhl c u P) =
      ∑ m : Mask h with P m, Alternant.extract a (fun u : Box h → Fin n => refined c u m) := by
  rw [← sum_extract a _ (fun m u => refined c u m)]
  apply congrArg (Alternant.extract a)
  funext u
  rw [expansion,sum_filter]

theorem descent_schur (m : Mask h) (ha : Antitone a) :
    Positive s (Alternant.extract a (fun u : Box h → Fin n => refined c u m)) := by
  have e : (fun u : Box h → Fin n => refined c u m) =
      (fun u : Box h → Fin n => (m.setup c).alternating u) :=
    funext fun u => (refine_eq c u m).symm
  rw [e]
  exact (m.setup c).positive ha

/-- Any set of allowed descent masks, including an individual monomial
in separate descent variables. -/
theorem positive (P : Mask h → Prop) (ha : Antitone a) :
    Positive s (Alternant.extract a (fun u => hhl c u P)) := by
  rw [selected]
  exact positive_sum _ _ (fun m => descent_schur c m ha)

/-- A single polynomial over ℕ in q and t. Its kth t-coefficient,
multiplied back by the denominator, is the alternating Schur
extraction from the ordinary HHL filling sum in that degree. -/
theorem macdonald_schur (h : T → ℕ) (ha : Antitone a) :
    ∃ Q : Polynomial ℕ[X], ∀ k : ℕ,
      (X-1)^s * (Q.coeff k).map (Nat.castRingHom ℤ) =
        Alternant.extract a (fun u : Box h → Fin n => macdonald c u k) := by
  have hp (m : Mask h) := descent_schur c m ha
  unfold Positive at hp
  choose p hp using hp
  refine ⟨∑ m, C (p m) * X^(major m),fun k => ?_⟩
  have hc : (∑ m, C (p m) * X^(major m) : Polynomial ℕ[X]).coeff k =
      ∑ m with major m = k, p m := by
    change Polynomial.lcoeff ℕ[X] k _ = _
    rw [map_sum,sum_filter]
    apply sum_congr rfl
    intro m _
    change (C (p m) * X^(major m) : Polynomial ℕ[X]).coeff k = _
    simp [eq_comm]
  rw [hc,Polynomial.map_sum,mul_sum]
  unfold macdonald
  rw [selected]
  refine sum_congr ?_ fun m _ => hp m
  ext m
  simp

end Ribbon

end Cumulants

end
end CommutingLifts
