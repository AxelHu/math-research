module

public import PriceWeyr.Cyclic

/-!
# Realizing every finite array of binary block multiplicities

Each object admits a finite binary space and an endomorphism with no
binary eigenvalues whose primary kernel counts have exactly the stated
heights. The realization is stable under binary direct sums.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Polynomial Binary Blocks

variable {V W : Type*} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]
variable {A : Module.End Bit V} {B : Module.End Bit W}

/-- In particular both A and A-I are injective. -/
def Regular (A : Module.End Bit V) : Prop :=
  ∀ t : Bit, Function.Injective (aeval A (X - C t))

theorem cyclic_regular (q : Label) (k : ℕ) : Regular (cyclic (q.val ^ k)) := by
  intro t
  apply cyclic_injective
  apply IsCoprime.pow_left
  apply q.property.2.1.coprime_iff_not_dvd.mpr
  intro h
  have hl := natDegree_le_of_dvd h (X_sub_C_ne_zero _)
  rw [natDegree_X_sub_C] at hl
  exact (show 1 < q.val.natDegree from q.property.2.2).not_ge hl

theorem eval_prod (A : Module.End Bit V) (B : Module.End Bit W) (P : Bit[X]) :
    aeval (A.prodMap B) P = (aeval A P).prodMap (aeval B P) := by
  change aeval (LinearMap.prodMapAlgHom Bit V W (A,B)) P = _
  rw [aeval_algHom_apply,aeval_prod_apply]
  rfl

theorem Regular.prod (ha : Regular A) (hb : Regular B) : Regular (A.prodMap B) := by
  intro t
  rw [eval_prod]
  exact (ha t).prodMap (hb t)

variable [Finite V] [Finite W]

theorem nullity_prod (A : Module.End Bit V) (B : Module.End Bit W) (P : Bit[X]) :
    nullity (A.prodMap B) P = nullity A P + nullity B P := by
  rw [nullity,eval_prod,LinearMap.ker_prodMap,(Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod]
  rfl

theorem Presents.prod {z z' : (Label × ℕ) →₀ ℤ}
    (ha : Presents A z) (hb : Presents B z') : Presents (A.prodMap B) (z+z') := by
  constructor
  · rw [Module.finrank_prod,Nat.cast_add,map_add,ha.1,hb.1]
  · intro q j hj
    rw [nullity_prod,Nat.cast_add,ha.2 q j hj,hb.2 q j hj]
    simp only [cumulative,add_apply,Finset.sum_add_distrib,mul_add]

/-- A realization on a finite binary space, without choosing a basis. -/
def Realized (x : Family Label) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module Bit E) (_ : Finite E) (T : Module.End Bit E),
    Regular T ∧ Presents T (heights x)

theorem Realized.zero : Realized 0 := by
  refine ⟨Fin 0 → Bit, inferInstance, inferInstance, inferInstance, 0, ?_, ?_⟩
  · exact fun _ _ _ _ => Subsingleton.elim _ _
  constructor
  · simp [Module.finrank_zero_of_subsingleton]
  · intro q j _
    simp [nullity, Module.finrank_zero_of_subsingleton, cumulative]

theorem Realized.add {x y : Family Label} (hx : Realized x) (hy : Realized y) :
    Realized (x+y) := by
  obtain ⟨E,_,_,_,S,hS,pS⟩ := hx
  obtain ⟨F,_,_,_,T,hT,pT⟩ := hy
  rw [Realized,map_add]
  exact ⟨E × F, inferInstance, inferInstance, inferInstance, S.prodMap T, hS.prod hT, pS.prod pT⟩

theorem Realized.one (q : Label) (k : ℕ) : Realized (Finsupp.single (q,k) 1) := by
  let P := q.val ^ (k+1)
  let _ : Module.Finite Bit (AdjoinRoot P) := (q.property.1.pow (k+1)).finite_adjoinRoot
  refine ⟨AdjoinRoot P, inferInstance, inferInstance, Module.finite_of_finite Bit,
    cyclic P, cyclic_regular q _, ?_⟩
  rw [heights_single, one_smul]
  exact cyclic_presents q k

theorem realized (x : Family Label) : Realized x := by
  induction x using Finsupp.induction with
  | zero => exact Realized.zero
  | single_add i n x _ _ ih =>
    apply Realized.add _ ih
    obtain ⟨q,k⟩ := i
    clear * - q k n
    induction n with
    | zero => rw [Finsupp.single_zero]; exact Realized.zero
    | succ n ih =>
      rw [Finsupp.single_add]
      exact ih.add (Realized.one q k)

end PhasePrices.Weyr.Probe
