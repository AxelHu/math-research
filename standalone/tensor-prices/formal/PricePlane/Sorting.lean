module

public import PricePlane.Compression
public import PricePlane.Control

/-!
# Programming the sorting permutation on compressed records

The input is indexed by a word with the same histogram as the reference
word. Each output station receives the same permutation of the copies,
realized on its own string alphabet. The joint coefficient calculation
below allows an arbitrary family of correlated outputs at these stations.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Matrix Fintype

variable {J : Type*} [DecidableEq J]

def readMatrix (p : Equiv.Perm J) : Matrix J J ℂ :=
  Matrix.of fun i j => if p i = j then 1 else 0

theorem read_unitary [Fintype J] (p : Equiv.Perm J) :
    (readMatrix p)ᴴ * readMatrix p = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply,← Equiv.sum_comp p.symm]
  simp [readMatrix,eq_comm]

theorem read_apply [Fintype J] {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : Equiv.Perm J) (x : J → V) (i : J) :
    ∑ j, readMatrix p i j • x j = x (p i) := by
  simp [readMatrix,ite_smul]

variable {I H : Type*} [Fintype H] [DecidableEq I]

def pullback (v : H → I) (w : Words v) (J : Type*) : Equiv.Perm (H → J) :=
  (sorting v w).arrowCongr (Equiv.refl J)

/-- Any external register can be left as a free parameter of x. -/
theorem controlled_sort [DecidableEq H] [Fintype J] [Nonempty J]
    {B : Type*} [LinearOrder B] [Fintype B] [Nonempty B]
    (e : (H → J) × (H → J) ≃ B) (v : H → I) :
    ∃ (encode : Words v → Register B →ₗᵢ[ℂ] Space B)
      (decode : Words v → Space B →ₗ[ℂ] Register B),
      (∀ w y, ‖decode w y‖ ^ 2 ≤ (card J : ℝ) ^ card H * ‖y‖ ^ 2) ∧
      (∀ w (x : (H → J) → Register B) i,
        decode w (middle e (fun j => encode w (x j)) i) = x (pullback v w J i)) := by
  obtain ⟨a,b,hb,h⟩ := controlled e
    (fun w : Words v => readMatrix (pullback v w J)) (fun w => read_unitary _)
  refine ⟨a,b,?_,?_⟩
  · simpa only [card_fun,Nat.cast_pow] using hb
  · intro w x i
    rw [h,read_apply]

/-- Joint application at all output stations removes all dependence of
the output amplitudes on the compressed control. The reference order is
arbitrary, hence can be chosen once for every control. -/
theorem joint_sort {S : Type*} {D : S → Type*} (v : H → I) (w : Words v)
    (U : I → ((s : S) → D s) → ℂ) (x : (s : S) → H → D s) :
    (∏ j, U (w.val j) (fun s => pullback v w (D s) (x s) j)) =
      ∏ j, U (v j) (fun s => x s j) := by
  rw [← Equiv.prod_comp (sorting v w)]
  simp [pullback,sorted]

end PhasePrices.Plane
