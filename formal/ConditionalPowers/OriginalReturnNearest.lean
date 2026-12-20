import ConditionalPowers.OriginalReturnPowers
import Mathlib.Topology.Algebra.OpenSubgroup

/-! If a closed subgroup of a compact isometry group were not open,
we could choose arbitrarily short nonidentity coset representatives
nearest to the identity. -/

noncomputable section
open Set Topology Filter
namespace ConditionalPowers.OriginalRotationTopology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Subgroup (Rot V)} [CompactSpace K]

def Nearest (H : Subgroup K) (x : K) : Prop :=
  ∀ h ∈ H, ‖step x‖ ≤ ‖step x - step h‖

theorem nearest (H : Subgroup K) (closed : IsClosed (H : Set K))
    {x : K} (hx : x ∉ H) :
    ∃ y : K, y ≠ 1 ∧ Nearest H y ∧ ‖step y‖ ≤ ‖step x‖ := by
  obtain ⟨h,hh,hm⟩ := closed.isCompact.exists_isMinOn
    ⟨1,H.one_mem⟩ (f := fun z => ‖step x - step z‖)
    (continuous_const.sub step_cont).norm.continuousOn
  let y := h⁻¹*x
  have hy : ‖step y‖ = ‖step x - step h‖ := by
    simpa [y] using left_invariant h⁻¹ x h
  refine ⟨y,?_,?_,?_⟩
  · intro he
    have e : h = x := (inv_mul_eq_one.mp he)
    exact hx (e ▸ hh)
  · intro g hg
    have e : ‖step y - step g‖ = ‖step x - step (h*g)‖ := by
      simpa [y] using left_invariant h⁻¹ x (h*g)
    rw [hy,e]
    exact hm (H.mul_mem hh hg)
  · rw [hy]
    have hb : ‖step x - step h‖ ≤ ‖step x - step (1 : K)‖ := hm H.one_mem
    simpa using hb

theorem small_representatives (H : Subgroup K) (closed : IsClosed (H : Set K))
    (failure : ¬ IsOpen (H : Set K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : K, y ≠ 1 ∧ Nearest H y ∧ ‖step y‖ < ε := by
  have hn : ∀ᶠ x : K in 𝓝 1, ‖step x‖ < ε :=
    step_cont.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have ex : ∃ x : K, ‖step x‖ < ε ∧ x ∉ H := by
    by_contra! h
    exact failure (H.isOpen_of_mem_nhds (g := 1) (hn.mono h))
  obtain ⟨x,hx,he⟩ := ex
  obtain ⟨y,hy,hm,h⟩ := nearest H closed he
  exact ⟨y,hy,hm,h.trans_lt hx⟩

theorem representatives (H : Subgroup K) (closed : IsClosed (H : Set K))
    (failure : ¬ IsOpen (H : Set K)) :
    ∃ x : ℕ → K, (∀ n, x n ≠ 1) ∧ (∀ n, Nearest H (x n)) ∧ Tendsto x atTop (𝓝 1) := by
  choose x hx hm he using fun n : ℕ => small_representatives H closed failure
    (show (0 : ℝ) < 1 / (n+1) by positivity)
  refine ⟨x,hx,hm,?_⟩
  apply (step_cont.isClosedEmbedding step_injective).isEmbedding.tendsto_nhds_iff.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Function.comp_apply,step_one,dist_zero_right]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) (fun n => (he n).le)

end ConditionalPowers.OriginalRotationTopology
