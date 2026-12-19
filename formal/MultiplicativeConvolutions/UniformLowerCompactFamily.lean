import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite cover makes both the choice of a continuous block minorant
and the resulting additive lower bound uniform over a compact family. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformLowerCompactFamily

open Filter Set Topology
open scoped Classical BigOperators

theorem compact_state_continuous_perturbation {P S : Type*} [TopologicalSpace P] [TopologicalSpace S]
    (F : P×S→ℝ) (hF : Continuous F) (p₀ : P) {K : Set S} (hK : IsCompact K)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p in 𝓝 p₀,∀ v∈K,|F (p,v)-F (p₀,v)|<ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro v _
  have h : Continuous (fun q : P×S=>|F q-F (p₀,q.2)|) :=
    (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).abs
  have he : |F (p₀,v)-F (p₀,v)|<ε := by simpa using hε
  exact h.continuousAt (isOpen_Iio.mem_nhds he)

theorem compact_uniform_constant {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    (R : P→ℝ→Prop) (hR : ∀ p a b,a≤b→R p a→R p b)
    (hLocal : ∀ p∈K,∃ M : ℝ,∀ᶠ q in 𝓝 p,R q M) :
    ∃ M : ℝ,0≤M ∧ ∀ p∈K,R p M := by
  choose M hM using hLocal
  obtain ⟨S,hS⟩ := hK.elim_nhds_subcover' (fun p hp=>{q | R q (M p hp)}) hM
  let C := ∑ q∈S,max (M q.val q.property) 0
  refine ⟨C,Finset.sum_nonneg (fun _ _=>le_max_right _ _),fun p hp=>?_⟩
  obtain ⟨q,hq,hqr⟩ := mem_iUnion₂.mp (hS hp)
  exact hR p _ _
    ((le_max_left _ _).trans (Finset.single_le_sum (fun _ _=>le_max_right _ _) hq)) hqr

end MultiplicativeConvolutions.UniformLowerCompactFamily
