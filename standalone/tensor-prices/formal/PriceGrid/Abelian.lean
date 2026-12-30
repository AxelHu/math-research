module

public import PriceGrid.Cuts
public import PriceGrid.Complement
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Reduction of arbitrary finite abelian alphabets

Each original site has its own primary decomposition. Replacing one
coordinate by its cyclic factors preserves both the code cardinality
and the cardinality of every projection onto a set of original sites.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

structure Factors (G : Type) [AddCommGroup G] where
  I : Type
  inst : Fintype I
  prime : I → ℕ
  exponent : I → ℕ
  hp : ∀ i, (prime i).Prime
  coord : G ≃+ ((i : I) → ZMod (prime i ^ exponent i))

attribute [instance] Factors.inst

theorem factors_exist (G : Type) [AddCommGroup G] [Finite G] :
    Nonempty (Factors G) := by
  obtain ⟨I, hI, p, hp, a, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  exact ⟨⟨I, hI, p, a, hp, e.trans (DirectSum.addEquivProd _)⟩⟩

variable {I : Type} {G : I → Type} [∀ i, AddCommGroup (G i)]

/-- An unconditional choice of primary coordinates at each site. -/
def decompose (G : I → Type) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] :
    ∀ i, Factors (G i) := fun i => Classical.choice (factors_exist (G i))

variable (F : ∀ i, Factors (G i))

abbrev Fine := (i : I) × (F i).I

abbrev Letter (j : Fine F) :=
  ZMod ((F j.1).prime j.2 ^ (F j.1).exponent j.2)

instance primeFact (j : Fine F) : Fact ((F j.1).prime j.2).Prime :=
  ⟨(F j.1).hp j.2⟩

def ports (j : Fine F) : Port (Letter F j) :=
  cyclicPort _ _

/-- A product of sitewise group isomorphisms, with their output
coordinates indexed by a single dependent sum. -/
def flatten : ((i : I) → G i) ≃+ ((j : Fine F) → Letter F j) where
  toFun x j := (F j.1).coord (x j.1) j.2
  invFun y i := (F i).coord.symm (fun k => y ⟨i,k⟩)
  left_inv x := by
    funext i
    exact (F i).coord.symm_apply_apply (x i)
  right_inv y := by
    funext j
    exact congrFun ((F j.1).coord.apply_symm_apply (fun k => y ⟨j.1,k⟩)) j.2
  map_add' x y := by
    funext j
    exact congrFun (map_add (F j.1).coord (x j.1) (y j.1)) j.2

variable (C : AddSubgroup ((i : I) → G i))

def splitCode : AddSubgroup ((j : Fine F) → Letter F j) :=
  C.map (flatten F).toAddMonoidHom

theorem split_card : Nat.card (splitCode F C) = Nat.card C :=
  (Nat.card_congr ((flatten F).addSubgroupMap C).toEquiv).symm

def flattenOn (s : I → Prop) (x : (i : Subtype s) → G i.val)
    (j : {j : Fine F // s j.1}) : Letter F j.val :=
  (F j.val.1).coord (x ⟨j.val.1,j.property⟩) j.val.2

theorem flattenOn_injective (s : I → Prop) : Function.Injective (flattenOn F s) := by
  intro x y h
  funext i
  apply (F i.val).coord.injective
  funext k
  exact congrFun h ⟨⟨i.val,k⟩, i.property⟩

/-- The projection onto a collection of full blocks agrees with
the corresponding projection in the original alphabet. -/
theorem projected_split_card (s : I → Prop) :
    Nat.card (projected (splitCode F C) (fun j => s j.1)) = Nat.card (projected C s) := by
  let f : projected C s → projected (splitCode F C) (fun j => s j.1) :=
    fun x => ⟨flattenOn F s x.val, by
      obtain ⟨_,a,rfl⟩ := x
      exact ⟨⟨flatten F a.val, a.val, a.property, rfl⟩, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (flattenOn_injective F s (congrArg Subtype.val he))
    · rintro ⟨_,⟨_,a,ha,rfl⟩,rfl⟩
      exact ⟨⟨_,⟨a,ha⟩,rfl⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem cut_split [Fintype I] [∀ i, Fintype (G i)] (s : I → Prop) :
    cut (splitCode F C) (fun j => s j.1) = cut C s := by
  simp only [cut, ← Nat.card_eq_fintype_card, split_card, projected_split_card F C s,
    projected_split_card F C (fun i => ¬s i)]

end PhasePrices.Grid
