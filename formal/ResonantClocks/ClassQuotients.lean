import ResonantClocks.CommonPrice

/-! Assemble the nested minimum from the quotient theorem on each
individual clock class. -/
noncomputable section
namespace ResonantClocks.LabelTests
open PadicOverlap Filter Topology

variable {J : Type*} [DecidableEq J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)]
    [∀ j, Module ℝ (Y j)] (H : ∀ j, Subgroup (Y j ≃ₗ[ℝ] Y j))

open Module

omit [DecidableEq J] in
def toFactors (U : ∀ j, Submodule ℝ (Y j)) :
    Submodule.pi Set.univ U ≃ₗ[ℝ] (∀ j, U j) where
  toFun x := fun j => ⟨x.val j,Submodule.mem_pi.mp x.property j (Set.mem_univ _)⟩
  invFun x := ⟨fun j => (x j).val,Submodule.mem_pi.mpr fun j _ => (x j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype J] [∀ j, FiniteDimensional ℝ (Y j)]

theorem split_rank {V : Submodule ℝ (∀ j, Y j)} (hV : Stable (operators H) V) :
    (finrank ℝ V : ℝ) = ∑ j, (finrank ℝ (factor V j) : ℝ) := by
  obtain ⟨U,_,rfl⟩ := (stable_iff H V).mp hV
  rw [factor_pi,(toFactors U).finrank_eq,Module.finrank_pi_fintype]
  push_cast
  rfl

def fixedAt (j : J) (U : Submodule ℝ (Y j)) : Prop :=
  ∀ g : Y j ≃ₗ[ℝ] Y j, g ∈ H j → U.map g.toLinearMap = U

def Nested (q h : ∀ j, Submodule ℝ (Y j) → ℝ) : Prop :=
  ∀ j U, fixedAt H j U → ∃ W, fixedAt H j W ∧ U ≤ W ∧
    q j U = (finrank ℝ W : ℝ) - finrank ℝ U + h j W ∧
    ∀ T, fixedAt H j T → U ≤ T → q j U ≤ (finrank ℝ T : ℝ) - finrank ℝ U + h j T

theorem class_quotients {q h : ∀ j, Submodule ℝ (Y j) → ℝ} (hn : Nested H q h) :
    QuotientPrices (operators H) (sumPrice q) (sumPrice h) := by
  intro V hV
  have hF := factor_invariant H hV
  choose W hW hle he hmin using fun j => hn j (factor V j) (hF j)
  let T := Submodule.pi Set.univ W
  have ht : Stable (operators H) T := pi_stable H hW
  refine ⟨T,ht,?_,?_,?_⟩
  · intro x hx
    exact Submodule.mem_pi.mpr fun j _ => hle j (single_mem H hV hx j 1 (H j).one_mem)
  · rw [split_rank H ht,split_rank H hV]
    unfold sumPrice T
    rw [factor_pi,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => he j
  · intro R hR hVR
    rw [split_rank H hR,split_rank H hV]
    unfold sumPrice
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact hmin j (factor R j) (factor_invariant H hR j)
      (Submodule.comap_mono (f := LinearMap.single ℝ Y j) hVR)

end ResonantClocks.LabelTests
