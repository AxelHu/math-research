import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic

/-! Passing from positive identity returns to density with
arbitrarily large time and letter counts. All bounds are encoded
in the sets S n; no commutativity of the letters is used. -/
noncomputable section
namespace ConditionalPowers.PositiveClockDensity
open Filter Set Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def deep (S : ℕ→Set G) : Set G := ⋂ n,closure (S n)

omit [Group G] [IsTopologicalGroup G] in
theorem deep_closed (S : ℕ→Set G) : IsClosed (deep S) :=
  isClosed_iInter fun _=>isClosed_closure

omit [Group G] [IsTopologicalGroup G] in
theorem deep_mem {S : ℕ→Set G} {x : G} : x∈deep S ↔ ∀ n,x∈closure (S n) :=
  Set.mem_iInter

theorem left_mul_deep {S : ℕ→Set G} {x y : G}
    (h : ∀ n a b,a∈S 0 → b∈S n → a*b∈S n)
    (hx : x∈S 0) (hy : y∈deep S) : x*y∈deep S := by
  apply deep_mem.mpr
  intro n
  exact closure_minimal
    (t:= (fun z=>x*z) ⁻¹' closure (S n))
    (fun b hb=>subset_closure (h n x b hx hb))
    (isClosed_closure.preimage (continuous_const.mul continuous_id))
    (deep_mem.mp hy n)

theorem deep_mul {S : ℕ→Set G} {x y : G}
    (h : ∀ n a b,a∈S 0 → b∈S n → a*b∈S n)
    (hx : x∈deep S) (hy : y∈deep S) : x*y∈deep S := by
  exact closure_minimal (t:=(fun z=>z*y) ⁻¹' deep S)
    (fun b hb=>left_mul_deep h hb hy)
    ((deep_closed S).preimage (continuous_id.mul continuous_const))
    (deep_mem.mp hx 0)

/-- Remove a prescribed last action from arbitrarily deep returns.
This is valid with noncommuting rotation generators. -/
theorem inverse_deep_of_returns {S : ℕ→Set G} {a : G}
    (h : ∀ n,(1:G)∈closure ((fun z=>z*a) '' S n)) :
    a⁻¹∈deep S := by
  apply deep_mem.mpr
  intro n
  have E : MapsTo (fun z=>z*a⁻¹) ((fun z=>z*a) '' S n) (S n) := by
    rintro _ ⟨z,hz,rfl⟩
    simpa only [mul_inv_cancel_right] using hz
  have H := closure_minimal (t:=(fun z=>z*a⁻¹) ⁻¹' closure (S n))
    (fun z hz=>subset_closure (E hz))
    (isClosed_closure.preimage (continuous_id.mul continuous_const))
    (h n)
  change 1*a⁻¹∈closure (S n) at H
  simpa only [one_mul] using H

/-- The closure of arbitrarily deep words contains the entire closed
generated group when it contains all generators and their inverses. -/
theorem closed_generated_subset_deep {S : ℕ→Set G} {A : Set G}
    (hmul : ∀ n a b,a∈S 0 → b∈S n → a*b∈S n)
    (h1 : (1:G)∈deep S) (hA : ∀ a∈A,a∈deep S ∧ a⁻¹∈deep S) :
    ((Subgroup.closure A).topologicalClosure : Set G) ⊆ deep S := by
  let B : Subgroup G :=
    { carrier := {z | z∈deep S ∧ z⁻¹∈deep S}
      one_mem' := ⟨h1,by simpa only [inv_one] using h1⟩
      mul_mem' := by
        intro x y hx hy
        refine ⟨deep_mul hmul hx.1 hy.1,?_⟩
        rw [mul_inv_rev]
        exact deep_mul hmul hy.2 hx.2
      inv_mem' := by
        intro x hx
        exact ⟨hx.2,by simpa only [inv_inv] using hx.1⟩ }
  have hB : IsClosed (B:Set G) := by
    change IsClosed (deep S ∩ (fun z:G=>z⁻¹) ⁻¹' deep S)
    exact (deep_closed S).inter ((deep_closed S).preimage continuous_inv)
  have hAB : Subgroup.closure A ≤ B := (Subgroup.closure_le B).2 hA
  exact fun x hx=>(Subgroup.topologicalClosure_minimal _ hAB hB hx).1

/-- A tail-concatenation criterion for density in the actual
topological closed group, simultaneously under all depth bounds. -/
theorem open_hits_deep_words {S : ℕ→Set G} {A : Set G}
    (hmul : ∀ n a b,a∈S 0 → b∈S n → a*b∈S n)
    (h1 : (1:G)∈deep S) (hA : ∀ a∈A,a∈deep S ∧ a⁻¹∈deep S)
    {x : G} (hx : x∈(Subgroup.closure A).topologicalClosure)
    (n : ℕ) {U : Set G} (hU : U∈𝓝 x) : ∃ y∈S n,y∈U := by
  have H := deep_mem.mp (closed_generated_subset_deep hmul h1 hA hx) n
  exact (mem_closure_iff_nhds.mp H U hU).imp (fun _ h=>⟨h.2,h.1⟩)

#print axioms inverse_deep_of_returns
#print axioms closed_generated_subset_deep
#print axioms open_hits_deep_words
end ConditionalPowers.PositiveClockDensity
