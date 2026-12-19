import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! A finite test for a block matrix pencil. The tested pivot blocks
can be singular. A rank-one correction turns any obstruction into
an endomorphism with too many independent eigenvectors. -/
noncomputable section
namespace QuadraticRank.Pencil

open Module Function
variable {K U X Y : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

def block (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y)
    (D : X →ₗ[K] Y) (x : K) : (U × X) →ₗ[K] U × Y :=
  ((x • (LinearMap.id : End K U) + E).coprod F).prod (C.coprod D)

/-- The rank condition on the full operator supplies a nontrivial
relation even after the last columns are restricted to one direction. -/
theorem relation (E : End K U) (F : X →ₗ[K] U) (C : U →ₗ[K] Y)
    (D : X →ₗ[K] Y) (x : K) (v : X)
    (h : finrank K (block E F C D x).range ≤ finrank K U) :
    ∃ u : U, ∃ t : K, (u,t) ≠ 0 ∧
      x • u + E u + t • F v = 0 ∧ C u + t • D v = 0 := by
  let i := (LinearMap.id : End K U).prodMap ((LinearMap.id : End K K).smulRight v)
  let T := (block E F C D x).rangeRestrict.comp i
  have hn : ¬ Injective T := by
    intro hin
    have hdim := LinearMap.finrank_le_finrank_of_injective hin
    rw [finrank_prod, finrank_self] at hdim
    exact Nat.not_succ_le_self _ (hdim.trans h)
  rw [Injective] at hn
  push Not at hn
  obtain ⟨a,b,he,hne⟩ := hn
  have hz : T (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hh : block E F C D x (i (a-b)) = 0 := congrArg Subtype.val hz
  refine ⟨(a-b).1,(a-b).2,sub_ne_zero.mpr hne, ?_⟩
  have pair := Prod.mk.inj hh
  simpa [block,i] using pair

/-- If a vector d can be appended to the pencil column b while
preserving all the indicated dependencies, then d vanishes. -/
theorem vanish {S : Finset K} (many : finrank K U < S.card)
    (E : End K U) (b : U) (C : U →ₗ[K] Y) (d : Y)
    (h : ∀ x ∈ S, ∃ u : U, ∃ t : K, (u,t) ≠ 0 ∧
      x • u + E u + t • b = 0 ∧ C u + t • d = 0) :
    d = 0 := by
  classical
  by_contra hd
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hd
  let G : End K U := (φ.comp C).smulRight b - E
  choose u t hrel using fun x : S => h x x.property
  have hv (x : S) : G.HasEigenvector (x : K) (u x) := by
    obtain ⟨hne,ht,hb⟩ := hrel x
    have hφ' := congrArg φ hb
    rw [map_add,map_smul,hφ,smul_eq_mul,mul_one,map_zero] at hφ'
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      change φ (C (u x)) • b - E (u x) = _
      rw [eq_neg_of_add_eq_zero_left hφ',neg_smul]
      calc
        _ = (x : K) • u x - ((x : K) • u x + E (u x) + t x • b) := by abel
        _ = _ := by rw [ht,sub_zero]
    · intro hu
      rw [hu,map_zero,map_zero,zero_add] at hφ'
      exact hne (Prod.ext hu hφ')
  have hi := G.eigenvectors_linearIndependent' (fun x : S => (x:K)) Subtype.val_injective u hv
  have hdim := hi.fintype_card_le_finrank
  rw [Fintype.card_coe] at hdim
  exact many.not_ge hdim

end QuadraticRank.Pencil
