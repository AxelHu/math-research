import ChainOptima.Envelope

/-! Residual families after prescribing some vertices. Every further
prescription is a strict extension in a well-founded relation. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α : Type*} {P : Set (Finset α)} {R T U : Finset α} {x : α}

def Further (P : Set (Finset α)) (U T : Finset α) : Prop := U ∈ P ∧ T ⊂ U

structure System (P : Set (Finset α)) : Prop where
  empty : ∅ ∈ P
  down : ∀ {T U : Finset α}, T ∈ P → U ⊆ T → U ∈ P
  wf : WellFounded (Further P)

def residual (P : Set (Finset α)) (R : Finset α) : Set (Finset α) :=
  {T | Disjoint T R ∧ T ∪ R ∈ P}

def allowed (P : Set (Finset α)) (R : Finset α) : Set α :=
  {x | x ∉ R ∧ insert x R ∈ P}

theorem residual_empty (hR : R ∈ P) : ∅ ∈ residual P R :=
  ⟨Finset.disjoint_empty_left _,by rwa [Finset.empty_union]⟩

theorem residual_single (hx : x ∈ allowed P R) : {x} ∈ residual P R := by
  refine ⟨Finset.disjoint_singleton_left.mpr hx.1,?_⟩
  simpa using hx.2

theorem residual_sub (h : System P) (ht : T ∈ residual P R) : T ∈ P :=
  h.down ht.2 Finset.subset_union_left

theorem residual_allowed (h : System P) (ht : T ∈ residual P R) (hx : x ∈ T) :
    x ∈ allowed P R := by
  refine ⟨Finset.disjoint_left.mp ht.1 hx,h.down ht.2 ?_⟩
  exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left R hx,Finset.subset_union_right⟩

theorem residual_erase (ht : T ∈ residual P R) (hx : x ∈ T) :
    T.erase x ∈ residual P (insert x R) := by
  refine ⟨Finset.disjoint_insert_right.mpr
    ⟨Finset.notMem_erase _ _,ht.1.mono_left (Finset.erase_subset _ _)⟩,?_⟩
  rw [← Finset.insert_union_comm, Finset.insert_erase hx]
  exact ht.2

theorem residual_restore (hx : x ∈ allowed P R) (hU : U ∈ residual P (insert x R)) :
    insert x U ∈ residual P R ∧ x ∉ U := by
  obtain ⟨hu,h⟩ := Finset.disjoint_insert_right.mp hU.1
  refine ⟨⟨Finset.disjoint_insert_left.mpr ⟨hx.1,h⟩,?_⟩,hu⟩
  rw [Finset.insert_union_comm]
  exact hU.2

theorem further_insert (hx : x ∈ allowed P R) : Further P (insert x R) R :=
  ⟨hx.2,Finset.ssubset_insert hx.1⟩

end ChainOptima
