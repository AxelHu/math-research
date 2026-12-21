import ProfileRigidity

/-! Conditional endpoint of Sections 6 and 7. The detection and orbit
assumptions refer to uncut data. They include the analytic inputs. -/

open ProfileRigidity

#check descendCommonKernelOn
#check SegmentWitness.fixedRelation
#check existsColumnReduction
#check ColumnReduction.annihilate_of_empty
#check existsReductionWithCancellation
#check SourceGaps.cut_balance
#check SourceGaps.cut_expansion
#check PositiveOrbit.obstruction

variable {ι R E K T G : Type*} [Fintype ι] [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup K] [Module R K] [CommRing T] [Algebra R T] [AddCommGroup G]
variable {S M N : Type*} [IsDomain R] [CommRing S] [IsDomain S] [IsDomain T]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

example (x : ι → M) (P : E →ₗ[R] M →ₗ[R] N)
    (C : Submodule R N) (α : ι → E)
    (hseg : ∀ I : Finset ι, I.Nonempty → ∀ V : ι → E, (∃ i ∈ I, V i ≠ 0) →
      (∑ i ∈ I, P (V i) (x i)) ∈ C → SegmentWitness R S x I)
    (Q : E →ₗ[R] K →ₗ[R] T) (ev : K →+ (ℝ → G)) (mass : T →+ ℝ) (D : T)
    (hev : Function.Injective ev) (hemb : Function.Injective (algebraMap R T))
    (hD : D ≠ 0)
    (horbit : ∀ B : ColumnReduction R x,
      Nonempty (PositiveOrbit B.basis B.den B.coeff α Q ev mass D)) :
    (∑ j, P (α j) (x j)) ∉ C :=
  noPositiveOrbitRelation x P C α hseg Q ev mass D hev hemb hD horbit
