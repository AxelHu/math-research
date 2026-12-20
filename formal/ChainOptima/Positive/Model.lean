import ChainOptima.Cone
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! A real vector parameter for an additive family of finite positive
measures. Only parameters in the cone are evaluated. All set costs
are restrictions of linear functionals on the parameter space. -/

noncomputable section
namespace ChainOptima.Positive

open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {E α : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace α] [PartialOrder α]

structure Family (E α : Type*) [AddCommGroup E] [Module ℝ E] [MeasurableSpace α]
    [PartialOrder α] where
  cone : Set E
  zero : (0 : E) ∈ cone
  add : ∀ {p q}, p ∈ cone → q ∈ cone → p+q ∈ cone
  scale : ∀ {s : ℝ} {p}, 0 ≤ s → p ∈ cone → s • p ∈ cone
  law : E → Measure α
  finite : ∀ p, IsFiniteMeasure (law p)
  mass : Set α → E →ₗ[ℝ] ℝ
  eval : ∀ {p}, p ∈ cone → ∀ S, mass S p = (law p).real S
  gap : ∀ {p}, p ∈ cone → ∃ e, DistanceGap (law p) e

attribute [instance] Family.finite

namespace Family

variable (C : Family E α)

def value (p : E) := chainDistance (C.law p)

def cost (T : Finset α) := C.mass (T : Set α)ᶜ

def region (g : E →ₗ[ℝ] ℝ) := {p | p ∈ C.cone ∧ C.value p = g p}

def upper (g : E →ₗ[ℝ] ℝ) : Prop := ∀ p ∈ C.cone, C.value p ≤ g p

def formula {ι : Type*} (g : ι → E →ₗ[ℝ] ℝ) : Prop :=
  (∀ i, C.upper (g i)) ∧ ∀ p ∈ C.cone, ∃ i, C.value p = g i p

def list {ι : Type*} (U : ι → Finset α) : Prop :=
  (∀ i, LinearSet (U i)) ∧ ∀ p ∈ C.cone, ∃ i, BestChain (C.law p) (U i)

def boundedCores (S : Set E) : Prop :=
  ∃ F : Finset α, ∀ p ∈ S, ∀ T, BestChain (C.law p) T →
    positiveCore (atom (C.law p)) T ⊆ F

theorem cost_eq {p : E} (hp : p ∈ C.cone) (T : Finset α) :
    C.cost T p = (C.law p).real (T : Set α)ᶜ := C.eval hp _

theorem cost_upper {T : Finset α} (ht : LinearSet T) : C.upper (C.cost T) := by
  intro p hp
  rw [C.cost_eq hp]
  exact distance_le _ _ ht

theorem best_iff {p : E} (hp : p ∈ C.cone) {T : Finset α} :
    BestChain (C.law p) T ↔ LinearSet T ∧ C.cost T p = C.value p := by
  rw [BestChain,C.cost_eq hp,value]

theorem attained {p : E} (hp : p ∈ C.cone) : ∃ T, BestChain (C.law p) T := by
  obtain ⟨_,he⟩ := C.gap hp
  exact he.attained

theorem add_value {p q : E} (hp : p ∈ C.cone) (hq : q ∈ C.cone) :
    C.value p + C.value q ≤ C.value (p+q) := by
  have hu := C.add hp hq
  obtain ⟨T,ht⟩ := C.attained hu
  rw [← ((C.best_iff hu).mp ht).2,map_add]
  exact add_le_add (C.cost_upper ht.1 _ hp) (C.cost_upper ht.1 _ hq)

theorem zero_value : C.value 0 = 0 := by
  obtain ⟨T,ht⟩ := C.attained C.zero
  rw [← ((C.best_iff C.zero).mp ht).2,map_zero]

theorem region_zero (g : E →ₗ[ℝ] ℝ) : (0:E) ∈ C.region g :=
  ⟨C.zero,C.zero_value.trans (map_zero g).symm⟩

theorem region_add {g : E →ₗ[ℝ] ℝ} (hg : C.upper g) {p q : E}
    (hp : p ∈ C.region g) (hq : q ∈ C.region g) : p+q ∈ C.region g := by
  have ha := C.add hp.1 hq.1
  refine ⟨ha,le_antisymm (hg _ ha) ?_⟩
  rw [map_add,← hp.2,← hq.2]
  exact C.add_value hp.1 hq.1

theorem region_sum {g : E →ₗ[ℝ] ℝ} (hg : C.upper g) {U : Finset E}
    (hu : (U:Set E) ⊆ C.region g) : ∑ p ∈ U, p ∈ C.region g := by
  induction U using Finset.induction_on with
  | empty => simpa using C.region_zero g
  | @insert p U hp ih =>
    rw [Finset.sum_insert hp]
    exact C.region_add hg (hu (Finset.mem_insert_self p U))
      (ih fun _ hx => hu (Finset.mem_insert_of_mem hx))

end Family

end ChainOptima.Positive
