import ChainOptima.UniformReduction
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Uniform finite reduction on each cardinality stratum of a hereditary
family. Vanishing at infinity suffices here, even without summability. -/

noncomputable section
namespace TangentChains

open ChainOptima
open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {D : Set (α → ℝ)}
    {S : Finset ι} {W : ι → α → ℝ} {n : ℕ}

def Hereditary (P : Set (Finset α)) : Prop :=
  ∀ ⦃U T : Finset α⦄, T ∈ P → U ⊆ T → U ∈ P

def cap (P : Set (Finset α)) (n : ℕ) : Set (Finset α) :=
  {T | T ∈ P ∧ T.card ≤ n}

theorem cap_system (hp : Hereditary P) (hne : P.Nonempty) (n : ℕ) :
    System (cap P n) := by
  obtain ⟨T,hT⟩ := hne
  refine ⟨⟨hp hT (Finset.empty_subset T),by simp⟩,?_,?_⟩
  · intro U V hu hv
    exact ⟨hp hu.1 hv,(Finset.card_le_card hv).trans hu.2⟩
  apply Subrelation.wf _ (measure (fun U : Finset α => n - U.card)).wf
  intro U V h
  change n - U.card < n - V.card
  have hu : U.card ≤ n := h.1.2
  have hv : V.card < U.card := Finset.card_lt_card h.2
  omega

def Represented (D : Set (α → ℝ)) (S : Finset ι) (W : ι → α → ℝ) : Prop :=
  ∀ w ∈ D, ∃ a : ι → ℝ, spanValue S W a = w

theorem finite_generators (D : Set (α → ℝ))
    [Module.Finite ℝ (Submodule.span ℝ D)]
    {B : (α → ℝ) → Prop} (hzero : B 0) (hb : ∀ w ∈ D, B w) :
    ∃ (S : Finset (α → ℝ)) (W : (α → ℝ) → α → ℝ),
      Represented D S W ∧ ∀ i, B (W i) := by
  obtain ⟨F,hF,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ D
  let V := fun i : α → ℝ => if i ∈ D then i else 0
  refine ⟨F,V,?_,?_⟩
  · intro w hw
    have hm : w ∈ Submodule.span ℝ (F : Set (α → ℝ)) := by
      rw [he]
      exact Submodule.subset_span hw
    obtain ⟨a,_,ha⟩ := Submodule.mem_span_finset.mp hm
    refine ⟨a,?_⟩
    funext x
    have hx := congrFun ha x
    rw [Finset.sum_apply] at hx
    refine Eq.trans ?_ hx
    exact Finset.sum_congr rfl fun i hi => by simp [V,hF hi]
  intro i
  by_cases hi : i ∈ D
  · simpa only [V,if_pos hi] using hb i hi
  simpa only [V,if_neg hi] using hzero

theorem cap_reduces (hp : Hereditary P) (hne : P.Nonempty)
    (S : Finset ι) (hw : ∀ i, Vanishes (W i)) (n : ℕ) {L : ℝ} (hl : 1 ≤ L) :
    ∃ F, Reduces (cap P n) F S W L := by
  apply system_reduction (cap_system hp hne n) S _ hl
  exact fun i => Controlled.of_height (n := n) (fun _ h => h.2) (hw i)

end TangentChains
