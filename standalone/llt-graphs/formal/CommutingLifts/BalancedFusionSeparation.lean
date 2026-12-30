module
public import CommutingLifts.BalancedFusionReadout
public import CommutingLifts.BalancedFusionCost

/-!
# The signed submatrix gives a lower bound at every filtration step
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace BalancedFusion

open Finset Module Cumulants
open scoped Classical

open ColorTable Equiv
variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
  [LinearOrder L] {g : Grid V C T} {p : Pairs T} {S : Finset V}
variable [Fintype V] [Fintype C] [Fintype L]
  {A : Stock V L} {r d : ℕ}

/-- All extensions of the same strip size at a given normalized level. -/
def eligible (g : Grid V C T) (p : Pairs T) (A : Stock V L)
    (r d : ℕ) (w : A.Word) : Prop :=
  ∃ S, #S = r ∧ Strip g p S ∧ Largest S (A.read w) ∧ Remaining g S (A.read w) ∧
    Strip.cost g p S (A.read w) - Strip.cost g p S g.level ≤ d

abbrev Row (g : Grid V C T) (p : Pairs T) (A : Stock V L)
    (r d : ℕ) := {w : A.Word // eligible g p A r d w}

namespace Row

variable (i : Row g p A r d)

def boxes := i.property.choose

omit [Fintype C] [Fintype L] in
theorem size : #i.boxes = r := i.property.choose_spec.1
omit [Fintype C] [Fintype L] in
theorem strip : Strip g p i.boxes := i.property.choose_spec.2.1
omit [Fintype C] [Fintype L] in
theorem largest : Largest i.boxes (A.read i.val) := i.property.choose_spec.2.2.1
omit [Fintype C] [Fintype L] in
theorem tableau : g.Valid (A.read i.val) :=
  i.strip.valid i.largest i.property.choose_spec.2.2.2.1
omit [Fintype L] in
theorem degree : g.inv (A.read i.val) p - g.minimum p ≤ d := by
  rw [i.strip.normalized i.largest]
  exact i.property.choose_spec.2.2.2.2

variable {K : Type*} [Field K]

def project (g : Grid V C T) (p : Pairs T) (A : Stock V L) (r d : ℕ) (K : Type*) [Field K] :
    (A.Word → K) →ₗ[K] (Row g p A r d → K) :=
  LinearMap.pi fun j => readout A K j.boxes j.val

def column (z : T → K) (i : Row g p A r d) :=
  project g p A r d K (vector g A z i.val)

theorem lower (z : T → K) {j : Row g p A r d} (h : i < j) :
    column z j i = 0 :=
  i.strip.vanishes i.largest i.tableau z h

variable [Fintype T] [CharZero K]

theorem invertible {z : T → K} (hz : Function.Injective z) :
    column z i i ≠ 0 :=
  i.strip.nonzero i.largest i.tableau z hz

theorem independent {z : T → K} (hz : Function.Injective z) :
    LinearIndependent K (column (g := g) (p := p) (A := A) (r := r) (d := d) z) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf j
  by_contra hn
  let S := univ.filter fun j => f j ≠ 0
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  let k := S.min' hs
  have hg : f k ≠ 0 := (mem_filter.mp (S.min'_mem hs)).2
  have h := congrFun hf k
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k (mem_univ _)] at h
  · exact (mul_ne_zero hg (k.invertible hz)) h
  · intro x _ hx
    by_cases ex : f x = 0
    · simp [ex]
    have he := S.min'_le x (mem_filter.mpr ⟨mem_univ _,ex⟩)
    rw [Pi.smul_apply,k.lower z (lt_of_le_of_ne he hx.symm),smul_zero]

/-- The normalized filtration evaluated at separated parameters.
The residual shift only multiplies every vector by the same unit. -/
def level (g : Grid V C T) (p : Pairs T) (A : Stock V L)
    (z : T → K) (d : ℕ) : Submodule K (A.Word → K) :=
  Submodule.span K (vector g A z ''
    {w | g.Valid (A.read w) ∧ g.inv (A.read w) p - g.minimum p ≤ d})

/-- Take the projection and then restrict to the chosen extension rows.
The latter restriction can only decrease rank. -/
theorem rank_le {z : T → K} (hz : Function.Injective z) (r d : ℕ) :
    Fintype.card (Row g p A r d) ≤
      finrank K ((level g p A z d).map (project g p A r d K)) := by
  let U := (level g p A z d).map (project g p A r d K)
  have hm (j : Row g p A r d) : column z j ∈ U :=
    ⟨_,Submodule.subset_span ⟨j.val,⟨j.tableau,j.degree⟩,rfl⟩,rfl⟩
  let f : Row g p A r d → U := fun j => ⟨column z j,hm j⟩
  have hi : LinearIndependent K f :=
    LinearIndependent.of_comp U.subtype (independent hz)
  exact hi.fintype_card_le_finrank

end Row

end BalancedFusion

end
end CommutingLifts
