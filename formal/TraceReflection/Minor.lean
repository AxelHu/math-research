import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic

/-! Ranks of integral witnesses and images modulo the quadratic relations. -/
open Module Matrix
namespace TraceReflection

variable {I J : Type*} [Fintype J] {r : ℕ}
  {K : Type*} [Field K]

theorem restrict_rank (A : Matrix I J K) (s : Fin r → I) (t : Fin r → J) :
    (A.submatrix s t).rank ≤ A.rank := by
  let B := A.submatrix s (Equiv.refl J)
  have h : (A.submatrix s t)ᵀ = Bᵀ.submatrix t (Equiv.refl (Fin r)) := rfl
  rw [← rank_transpose, h]
  exact (rank_submatrix_le _ _ _).trans
    ((rank_transpose B).le.trans (rank_submatrix_le _ _ _))

/-- A nonzero minor after reduction suffices. There is no requirement that
all the relations, or either separate block, retain their original rank. -/
theorem rank_witness [CharZero K] (A : Matrix I J ℤ)
    (s : Fin r → I) (t : Fin r → J) {p : ℕ}
    (h : ((Int.castRingHom (ZMod p)).mapMatrix (A.submatrix s t)).det ≠ 0) :
    r ≤ (A.map (Int.castRingHom K)).rank := by
  rw [← RingHom.map_det] at h
  have hn : (A.submatrix s t).det ≠ 0 := by
    intro he
    exact h (by rw [he, map_zero])
  have hu : IsUnit ((Int.castRingHom K).mapMatrix (A.submatrix s t)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hn
  have hr := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fin] at hr
  exact hr.ge.trans (restrict_rank (A.map (Int.castRingHom K)) s t)

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Dimension added by the dual restriction rows L to the relations R. -/
theorem quotient_increment (R L : Submodule K V) :
    finrank K (L.map R.mkQ) + finrank K R = finrank K (R ⊔ L : Submodule K V) := by
  let P := R ⊔ L
  let D := R.comap P.subtype
  have he : D.map P.subtype = R := by
    apply Submodule.map_comap_eq_self
    rw [Submodule.range_subtype]
    exact le_sup_left
  have hf : finrank K D = finrank K R := by
    have h := (D.equivMapOfInjective P.subtype P.subtype_injective).finrank_eq
    rw [he] at h
    exact h
  have hq := (R.mkQ.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at hq
  have hbot : R.map R.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hker : x ∈ R.mkQ.ker := by rwa [Submodule.ker_mkQ]
    exact (LinearMap.mem_ker.mp hker : R.mkQ x = 0)
  have hm : P.map R.mkQ = L.map R.mkQ := by
    rw [show P = R ⊔ L from rfl, Submodule.map_sup, hbot, bot_sup_eq]
  rw [hm, hf] at hq
  exact hq

/-- Apply the bound before subtracting the rank of the relations.
The nonzero top layer supplies the opposite inequality. -/
theorem nonic_corank (R L : Submodule K V) (H : ℕ)
    (base : finrank K R = 2 * (658008 - 98280))
    (bound : 1139930 ≤ finrank K (R ⊔ L : Submodule K V))
    (corank : H + finrank K (L.map R.mkQ) ≤ 20475) (nonzero : 0 < H) :
    H = 1 ∧ finrank K (L.map R.mkQ) = 20474 ∧ 15771484507250 + H = 15771484507251 := by
  have h := quotient_increment R L
  omega

end TraceReflection
