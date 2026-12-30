module
public import CommutingLifts.WheelBoundHecke

/-!
# The lcm numerator under a specialization trivializing a monomial generator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WheelBound

open Finset
open scoped Classical

namespace Taylor

variable {ι σ R : Type*} [DecidableEq ι] [Fintype σ] [CommRing R]

/-- A finite list of monomials. Redundant and repeated generators are allowed. -/
def mon (e : ι → σ → ℕ) (z : σ → R) (S : Finset ι) : R :=
  ∏ j, z j ^ S.sup (fun i => e i j)

def numerator (e : ι → σ → ℕ) (z : σ → R) (S : Finset ι) : R :=
  ∑ U ∈ S.powerset, (-1 : R)^U.card * mon e z U

theorem split (S : Finset ι) {i : ι} (hi : i ∉ S) (F : Finset ι → R) :
    ∑ U ∈ (insert i S).powerset, F U =
      ∑ U ∈ S.powerset, (F U + F (insert i U)) := by
  have hd : Disjoint S.powerset (S.powerset.image (insert i)) := by
    rw [disjoint_left]
    intro U hu he
    obtain ⟨V, _, rfl⟩ := mem_image.mp he
    exact hi (mem_powerset.mp hu (mem_insert_self i V))
  have hin : Set.InjOn (fun U : Finset ι => insert i U) (S.powerset : Set (Finset ι)) := by
    intro U hu V hv he
    have hU : i ∉ U := fun h => hi (mem_powerset.mp hu h)
    have hV : i ∉ V := fun h => hi (mem_powerset.mp hv h)
    simpa [hU, hV] using congrArg (fun A : Finset ι => A.erase i) he
  rw [powerset_insert, sum_union hd, sum_image hin, sum_add_distrib]

omit [DecidableEq ι] in
theorem neutral (e : ι → σ → ℕ) (z : σ → R) (i : ι)
    (h : ∀ j, e i j = 0 ∨ z j = 1) (S : Finset ι) :
    (∏ j, z j ^ (e i j ⊔ S.sup (fun a => e a j))) = mon e z S := by
  apply prod_congr rfl
  intro j _
  rcases h j with hj | hj <;> simp [hj]

theorem vanish (e : ι → σ → ℕ) (z : σ → R) (S : Finset ι)
    {i : ι} (hi : i ∈ S) (h : ∀ j, e i j = 0 ∨ z j = 1) :
    numerator e z S = 0 := by
  unfold numerator
  rw [← insert_erase hi, split _ (notMem_erase i S)]
  apply sum_eq_zero
  intro U hu
  have hiU : i ∉ U := fun h => notMem_erase i S (mem_powerset.mp hu h)
  have hmon : mon e z (insert i U) = mon e z U := by
    simpa only [mon, sup_insert] using neutral e z i h U
  rw [card_insert_of_notMem hiU, pow_succ, hmon]
  ring

end Taylor

end WheelBound

end
end CommutingLifts
