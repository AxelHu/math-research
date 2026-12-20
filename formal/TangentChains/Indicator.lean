import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Basic

/-! A sequence of finite subsets of any set has a subsequence on
which all membership indicators are eventually constant. -/

noncomputable section
namespace TangentChains

open Filter Topology
open scoped Classical

variable {α : Type*} {T : ℕ → Finset α} {A : Set α}

def IndicatorLimit (T : ℕ → Finset α) (A : Set α) : Prop :=
  ∀ x, ∀ᶠ j in atTop, (x ∈ T j ↔ x ∈ A)

theorem indicator_subsequence (T : ℕ → Finset α) :
    ∃ (φ : ℕ → ℕ) (A : Set α), StrictMono φ ∧ IndicatorLimit (T ∘ φ) A := by
  let S := ⋃ j, (T j : Set α)
  have hs : S.Countable := Set.countable_iUnion fun j => (T j).finite_toSet.countable
  letI := hs.to_subtype
  let f (j : ℕ) (x : S) := decide (x.val ∈ T j)
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq f
  refine ⟨φ,{x | ∃ h : x ∈ S, a ⟨x,h⟩ = true},hφ,?_⟩
  intro x
  by_cases hx : x ∈ S
  · have hh := tendsto_pi_nhds.mp ha ⟨x,hx⟩
    rw [nhds_discrete,tendsto_pure] at hh
    filter_upwards [hh] with j hj
    change decide (x ∈ T (φ j)) = a ⟨x,hx⟩ at hj
    simp only [Function.comp_apply]
    exact ⟨fun h => ⟨hx,hj.symm.trans (decide_eq_true h)⟩,
      fun ⟨_,h⟩ => of_decide_eq_true (hj.trans h)⟩
  exact Eventually.of_forall fun j =>
    ⟨fun h => (hx (Set.mem_iUnion.mpr ⟨φ j,h⟩)).elim,fun ⟨h,_⟩ => (hx h).elim⟩

theorem IndicatorLimit.on_finset (h : IndicatorLimit T A) (U : Finset α) :
    ∀ᶠ j in atTop, ∀ x ∈ U, (x ∈ T j ↔ x ∈ A) :=
  (eventually_all_finset U).mpr (fun x _ => h x)

theorem IndicatorLimit.contains (h : IndicatorLimit T A) {U : Finset α} (hu : (U : Set α) ⊆ A) :
    ∀ᶠ j in atTop, U ⊆ T j := by
  filter_upwards [h.on_finset U] with j hj
  exact fun x hx => (hj x hx).mpr (hu hx)

end TangentChains
