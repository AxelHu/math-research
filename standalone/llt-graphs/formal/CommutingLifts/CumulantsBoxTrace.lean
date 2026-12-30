module
public import CommutingLifts.CumulantsPowerBox

/-!
# The perfect trace on a box of monomials with arbitrary coefficients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Coordinate.PowerBox
open Cochains MvPolynomial Finset
open scoped Classical

variable {K : Type*} [CommRing K] {s k i : ℕ} (N : ℕ)

def corner (s : ℕ) : Index s := Finsupp.equivFunOnFinite.symm (fun _ => N)

theorem corner_at (j : Fin s) : corner N s j = N :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : Fin s => N)) j

theorem below (n : Index s) : n ≤ corner N s ↔ Low N s n :=
  ⟨fun h j _ => (h j).trans (corner_at N _).le,
    fun h j => (h j j.isLt).trans (corner_at N _).ge⟩

theorem extreme {p : Pol K s} (hp : p ∈ zone N K s s) : p.coeff (corner N s) = 0 :=
  hp _ ((below N _).mp le_rfl)

theorem detects (p : Pol K s) :
    p ∈ zone N K s s ↔ ∀ a : Pol K s, (a*p).coeff (corner N s) = 0 := by
  refine ⟨fun hp a => extreme N ((zone N K s s).mul_mem_left a hp),?_⟩
  intro h n hn
  have he := h (monomial (corner N s - n) 1)
  have hz := coeff_monomial_mul n (corner N s - n) 1 p
  rw [tsub_add_cancel_of_le ((below N _).mpr hn),one_mul] at hz
  exact hz.symm.trans he

theorem witness (f : Index s → K) :
    ∃ p : Pol K s, ∀ n, n ≤ corner N s → p.coeff n = f (corner N s - n) := by
  let w := fun n => if n ≤ corner N s then f (corner N s - n) else 0
  have hw (n) (h : w n ≠ 0) : n ∈ (antidiagonal (corner N s)).image Prod.fst := by
    have hn : n ≤ corner N s := by by_contra he; exact h (ite_eq_right he)
    exact mem_image.mpr ⟨(n,corner N s-n),mem_antidiagonal.mpr (add_tsub_cancel_of_le hn),rfl⟩
  obtain ⟨p,hp⟩ := assemble w _ hw
  exact ⟨p,fun n hn => (hp _).trans (ite_eq_left hn)⟩

variable {W : Type*} [AddCommGroup W] [Module K W] [Module (Pol K s) W]
    [IsScalarTower K (Pol K s) W]

/-- The complementary-exponent description of the trace pairing. -/
theorem trace_witness (f : W →ₗ[K] K)
    (h : ∀ j : Fin s, ∀ v : W, f ((X j ^ (N+1) : Pol K s) • v) = 0) (v : W) :
    ∃ p : Pol K s, ∀ a : Pol K s, (a*p).coeff (corner N s) = f (a • v) := by
  obtain ⟨p,hp⟩ := witness N (fun n : Index s => f ((monomial n 1 : Pol K s) • v))
  refine ⟨p,fun a => ?_⟩
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul,AddMonoidAlgebra.coeff_add,_root_.add_apply,ha,hb,add_smul,map_add]
  | monomial n c =>
    rw [coeff_monomial_mul']
    by_cases hn : n ≤ corner N s
    · rw [ite_eq_left hn,hp _ tsub_le_self,tsub_tsub_cancel_of_le hn]
      have he : monomial n c = algebraMap K (Pol K s) c * monomial n 1 := by
        change _ = C c * monomial n 1
        rw [C_mul_monomial,mul_one]
      rw [he,mul_smul,IsScalarTower.algebraMap_smul,map_smul f c,smul_eq_mul]
    · rw [ite_eq_right hn]
      obtain ⟨j,hj⟩ : ∃ j, N < n j := by
        by_contra! hh
        exact hn ((below N n).mpr fun l _ => hh l)
      let e := Finsupp.single j (N+1)
      have hm : monomial n c = X j ^ (N+1) * monomial (n-e) c := by
        rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,
          add_tsub_cancel_of_le (show e ≤ n from Finsupp.single_le_iff.mpr hj)]
      rw [hm,mul_smul,h]

end Coordinate.PowerBox

end Cumulants

end
end CommutingLifts
