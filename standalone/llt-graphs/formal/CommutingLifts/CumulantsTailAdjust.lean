module
public import CommutingLifts.CumulantsTail

/-!
# No additional leading relations from the discarded rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Cochains Coordinate.PowerBox
open scoped Classical

variable {s k n N : ℕ} {I K : Type*} [LinearOrder I] [Fintype I]
    [CommRing K] [IsDomain K] (F : System K s I)
attribute [local instance] ChainWeight.partType ChainWeight.cellType

attribute [local instance] slots projective

variable (i : I)


/-- There is no obstruction at the second dual term, even at s=0. -/
theorem dual_second (b : Covector (Pol K s) F.diagram.Vec 1)
    (hb : ∀ x, b (F.diagram.boundary 1 x) = 0) :
    ∃ c : Covector (Pol K s) F.diagram.Vec 2, ∀ v, c (F.diagram.boundary 2 v) = b v := by
  by_cases hs : 1 ≤ s
  · let P := powers F.bound K s
    have hh : P.Closed F.diagram.complex 0 1 b := by
      intro x
      rw [P.base,Ideal.mem_bot]
      exact hb x
    obtain ⟨c,hc⟩ := F.polynomial_resolution.dual_zero (by decide : 0 < 1) hs hh
    refine ⟨c,fun v => ?_⟩
    have he := hc v
    rw [Parameters.base,Ideal.mem_bot,sub_eq_zero] at he
    exact he.symm
  · exact ⟨0,fun v => by rw [F.above_top 1 (by omega) v]; simp⟩

/-- A form supported in the first i rows. -/
def Prefix (a : Forms K s I) : Prop := ∀ j, i < j → a (Pi.single j 1) = 0

omit [IsDomain K] in
theorem Prefix.tail {a : Forms K s I} (ha : Prefix i a) (x : Later i → Pol K s) :
    a (tailEmbedding i x) = 0 := by
  have he (v : I → Pol K s) : ∑ j, v j • Pi.single j (1 : Pol K s) = v := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  rw [← he (tailEmbedding i x),map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases h : i < j
  · rw [ha j h,smul_zero]
  · rw [tail_before i x (le_of_not_gt h),zero_smul]

/-- A relation supported in the prefix can be written using a form on
the second term supported in the very same prefix. Subtract the dual
boundary of an extension of the primitive on the final segment. -/
theorem adjust {a : Forms K s I} (ha : Prefix i a) (hr : a ∈ F.relations) :
    ∃ b : Covector (Pol K s) F.diagram.Vec 1,
      (∀ v, b (F.diagram.boundary 1 v) = a (F.readAt (root s) v)) ∧
      ∀ v, b ((F.tailMap i).app 2 v) = 0 := by
  have he := (F.pairCuts_kernel a).mpr hr
  obtain ⟨b,hb⟩ := (F.polynomial_resolution.dual_kernel (a.comp (F.readAt (root s)))).mp he
  have he' (v) : b (F.diagram.boundary 1 v) = a (F.readAt (root s) v) :=
    LinearMap.congr_fun hb v
  let j := F.tailMap i
  have hx (x) : (b.comp (j.app 2)) ((F.tail i).diagram.boundary 1 x) = 0 := by
    change b (j.app 2 ((F.tail i).diagram.complex.d 1 x)) = 0
    rw [← j.sq]
    exact (he' _).trans (ha.tail i ((F.tail i).readAt (root s) x))
  obtain ⟨c,hc⟩ := (F.tail i).dual_second _ hx
  let t := c.comp (F.tailRead i 3)
  refine ⟨b - t.comp (F.diagram.boundary 2),?_,?_⟩
  · intro v
    rw [LinearMap.sub_apply,LinearMap.comp_apply,Chains.Diagram.boundary_boundary,
      map_zero,sub_zero,he']
  · intro v
    change b (j.app 2 v) - t (F.diagram.complex.d 2 (j.app 2 v)) = 0
    rw [j.sq,sub_eq_zero]
    change _ = c (F.tailRead i 3 ((F.tailMap i).app 3 _))
    rw [F.tailRead_map]
    exact (hc v).symm

end Restrictions.System

end Cumulants

end
end CommutingLifts
