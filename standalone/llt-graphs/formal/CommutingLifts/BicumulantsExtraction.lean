module
public import CommutingLifts.BicumulantsModule

/-!
# Bigraded Schur coefficients of the apolar modules
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv AddMonoidAlgebra Alternant
namespace Packed

variable {B G : Type*} [Fintype B] (D : Packed B G)
  (K : Type*) [Field K] {n : ℕ} (a : Fin n → ℕ)

def schur : Bivar :=
  ∑ m ∈ Iic D.bidegree, single m (extract a (Alternant.rank (D.action m K)))

theorem schur_coeff (d : Bi) :
    (D.schur K a).coeff d =
      if d ≤ D.bidegree then extract a (Alternant.rank (D.action d K)) else 0 := by
  simp [schur,coeff_sum,Finsupp.single_apply]

theorem off_size (h : (∑ i, a i) ≠ Fintype.card B) : D.schur K a = 0 := by
  simp [schur,zero_of_size _ h]

theorem by_projector [Fintype G] (c : Perm B → K)
    (hc : ∀ d, (finrank K (Fourier.op (D.action d K) c).range : ℤ) =
      extract a (Alternant.rank (D.action d K))) :
    D.schur K a = D.polynomial c := by
  apply AddMonoidAlgebra.ext
  ext d
  rw [D.schur_coeff,← hc,D.filtered_rank]
  change _ = (D.mult c d : ℤ)
  by_cases h : d ≤ D.bidegree
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,not_ne_iff.mp (mt (D.support_le c d) h),Int.natCast_zero]

end Packed

open Restrictions ChainWeight
namespace Painted

universe u v
variable {B : Type u} {C H : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h s : ℕ} (S : Painted B C H h s) [Fintype B] (K : Type v) [Field K]
  {n : ℕ} (a : Fin n → ℕ)

attribute [local instance] ChainWeight.partType

def schurSum : Bivar :=
  ∑ p : Part h, ∑ q : Part s, (weight p * weight q) • (S.diagrams (p,q)).schur K a

/-- Two-dimensional positivity with the full periodic denominator,
on an arbitrary finite alphabet, from the one-diagram n! input. -/
theorem schur [CharZero K] [IsAlgClosed K] (ha : Antitone a)
    (hf : FactorialInput K B)
    (d : Fin h → ℕ) (e : Fin s → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hx : Wedge.allowed S.horizontal S.height d)
    (hy : Wedge.allowed S.vertical S.width e) :
    ∃ Q : Bivar, (∀ m, 0 ≤ Q.coeff m) ∧ denominator d e * Q = S.schurSum K a := by
  by_cases hs : (∑ i, a i) = Fintype.card B
  · obtain ⟨c,hc,hE⟩ := Fourier.young.{max u v} K B ha hs
    obtain ⟨Q,hQ,h⟩ := S.projected c hf hc d e hd he hx hy
    refine ⟨Q,hQ,h.trans ?_⟩
    unfold numerator schurSum
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    rw [(S.diagrams (p,q)).by_projector K a c (fun m => hE _)]
  · exact ⟨0,by simp,by simp [schurSum,Packed.off_size _ K a hs]⟩

end Painted

end Bicumulants

end
end CommutingLifts
