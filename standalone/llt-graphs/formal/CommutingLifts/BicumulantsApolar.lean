module
public import CommutingLifts.BicumulantsConvolution

/-!
# The determinant of the pairing from a nonzero scalar minor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix
namespace Filtered
variable {B G I K R : Type*} [Fintype B] [Fintype I] [Field K] [CommRing R] [Algebra K R]
  (T : Filtered B I K) (D : Board B G R)
  (u v : I → Word B G)

/-- Top-degree matrix, with entries signed coefficients in a product of
alternants. The condition on the determinant is over K only. -/
def scalar : Matrix I I K :=
  .of fun i j => ∑ g : Perm B, T.c g * (D.top (u i) ((v j).act g) : K)

omit [CommRing R] [Algebra K R] in
theorem scalar_zero (i j : I) (h : total (u i).wt + total (v j).wt ≠ D.vol) :
    T.scalar D u v i j = 0 := by
  refine sum_eq_zero fun g _ => ?_
  rw [D.top_zero _ _ (by rwa [Word.wt_act]),Int.cast_zero,mul_zero]

theorem scalar_entry (i j : I) (h : total (u i).wt + total (v j).wt ≤ D.vol) :
    (T.backward D u * T.forward D v) i j =
      D.denom * algebraMap K R (T.scalar D u v i j) := by
  rw [T.pairing,scalar,of_apply,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro g _
  rw [D.top_pair _ _ (by rwa [Word.wt_act]),map_mul,map_intCast]
  ring


omit [CommRing R] [Algebra K R] in
theorem full_weight (hf : (T.scalar D u v).det ≠ 0) (σ : Perm I) :
    (∑ i, (total (u (σ i)).wt + total (v i).wt)) = ∑ _i : I, D.vol := by
  obtain ⟨τ,ht⟩ : ∃ τ : Perm I, ∀ i, total (u (τ i)).wt + total (v i).wt = D.vol := by
    by_contra! h
    apply hf
    rw [det_apply']
    refine sum_eq_zero fun τ _ => ?_
    obtain ⟨i,hi⟩ := h τ
    rw [prod_eq_zero (f := fun j => T.scalar D u v (τ j) j) (mem_univ i)
      (T.scalar_zero D u v _ _ hi),mul_zero]
  have he := sum_congr (s₁ := univ) rfl fun i _ => ht i
  rw [← he,sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => total (u i).wt),
    Equiv.sum_comp τ (fun i => total (u i).wt)]

theorem normalized_det [IsDomain R] (hd : D.denom ≠ 0) (hf : (T.scalar D u v).det ≠ 0)
    (M : Matrix I I R) (hm : T.backward D u * T.forward D v = D.denom • M) :
    M.det = algebraMap K R (T.scalar D u v).det := by
  rw [RingHom.map_det,det_apply',det_apply']
  apply sum_congr rfl
  intro σ _
  by_cases h : ∀ i, total (u (σ i)).wt + total (v i).wt ≤ D.vol
  · refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
    apply mul_left_cancel₀ hd
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,← T.scalar_entry D u v _ _ (h i),hm,
      Matrix.smul_apply,smul_eq_mul]
  · have hx : ∃ i, total (u (σ i)).wt + total (v i).wt < D.vol := by
      by_contra! hn
      have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hn i)).mp
        (T.full_weight D u v hf σ).symm
      exact h fun i => (he i (mem_univ _)).ge
    obtain ⟨i,hi⟩ := hx
    have hz : T.scalar D u v (σ i) i = 0 := T.scalar_zero D u v _ _ hi.ne
    have ha := T.scalar_entry D u v _ _ hi.le
    rw [hm,Matrix.smul_apply,smul_eq_mul,hz,map_zero] at ha
    have h0 := mul_left_cancel₀ hd ha
    have hr : (algebraMap K R).mapMatrix (T.scalar D u v) (σ i) i = 0 := by
      rw [RingHom.mapMatrix_apply,Matrix.map_apply,hz,map_zero]
    rw [prod_eq_zero (f := fun k => M (σ k) k) (mem_univ i) h0,
        prod_eq_zero (f := fun k => (algebraMap K R).mapMatrix
          (T.scalar D u v) (σ k) k) (mem_univ i) hr]

end Filtered

end Bicumulants

end
end CommutingLifts
