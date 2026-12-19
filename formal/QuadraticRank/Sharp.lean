import QuadraticRank.Kernel

/-! The exceptional parameters can be any prescribed set of the
pivot dimension.  This also tests the bound over finite fields. -/
noncomputable section
namespace QuadraticRank.Pencil
open Module

variable {K : Type*} [Field K]

def negativeDiagonal (S : Finset K) : End K (S → K) where
  toFun u i := -(i : K) * u i
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

def witness (S : Finset K) (x : K) : End K ((S → K) × K) :=
  block (negativeDiagonal S) 0 0 LinearMap.id x

theorem witness_apply (S : Finset K) (x : K) (p : (S → K) × K) :
    witness S x p = (fun i : S => (x - (i : K)) * p.1 i, p.2) := by
  ext i
  · simp [witness, block, negativeDiagonal, add_mul, sub_eq_add_neg]
  · simp [witness, block]

theorem witness_injective (S : Finset K) (x : K) :
    Function.Injective (witness S x) ↔ x ∉ S := by
  classical
  constructor
  · intro inj hx
    let i : S := ⟨x,hx⟩
    let p : (S → K) × K := (Pi.single i 1, 0)
    have hz : witness S x p = 0 := by
      rw [witness_apply]
      refine Prod.ext ?_ rfl
      funext j
      by_cases h : j = i
      · subst j
        simp [i]
      · simp [p,Pi.single_eq_of_ne h]
    have hp := inj (hz.trans (map_zero (witness S x)).symm)
    have test := congrArg (fun z : (S → K) × K => z.1 i) hp
    simp [p] at test
  · intro hx p q h
    rw [witness_apply,witness_apply,Prod.mk.injEq] at h
    refine Prod.ext (funext fun i => ?_) h.2
    have ne : x ≠ (i : K) := fun e => hx (e.symm ▸ i.property)
    exact mul_left_cancel₀ (sub_ne_zero.mpr ne) (congrFun h.1 i)

/-- With a pivot of dimension |S| and D the identity, the rank bound
holds at exactly S. In particular |S| samples do not suffice. -/
theorem sharp (S : Finset K) (x : K) :
    finrank K (witness S x).range ≤ S.card ↔ x ∈ S := by
  classical
  have dim := (witness S x).finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_coe] at dim
  have h : finrank K (witness S x).ker = 0 ↔ x ∉ S := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, witness_injective]
  have mem : x ∈ S ↔ finrank K (witness S x).ker ≠ 0 := by rw [ne_eq,h,not_not]
  rw [mem]
  omega

end QuadraticRank.Pencil
