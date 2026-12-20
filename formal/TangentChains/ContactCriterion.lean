import TangentChains.Perturbation
import ChainOptima.Obstruction.Weights

/-! A curve of supporting forms rules out stability as soon as its
base form attains the prescribed maximum at the new contacts. -/

noncomputable section
namespace TangentChains

open ChainOptima.Obstruction Filter Topology
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}

theorem maximum_exists [Finite ι] [Nonempty ι] (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) :
    ∃ R : E → ℝ, MaximumOn K F R := by
  letI := Fintype.ofFinite ι
  have hx (p : E) := Finset.exists_max_image Finset.univ (fun i => F i p) Finset.univ_nonempty
  choose i _ hi using hx
  exact ⟨fun p => F (i p) p,fun p _ =>
    ⟨fun j => hi p j (Finset.mem_univ _),i p,rfl⟩⟩

variable [FiniteDimensional ℝ E]

theorem unstable_by_contacts (hk : Submodule.span ℝ K = ⊤)
    (Q : ℝ → E →ₗ[ℝ] ℝ) (hc : ∀ p ∈ K, ContinuousAt (fun t => Q t p) 0)
    (hf : ∀ t, 0 ≤ t → t < 1/2 → Q t ∈ DualFace K R) (hb : ∀ p ∈ K, Q 0 p ≤ R p)
    (ha : ∀ t, 0 < t → t < 1/2 → ∃ p ∈ K, Q t p = 0 ∧ Q 0 p = R p ∧ 0 < R p) :
    ¬Stable K R := by
  intro hs
  let u := fun j => r (j+1)
  have hu (j) : 0 < u j := r_pos _
  have hv (j) : u j < 1/2 := (r_anti (Nat.succ_pos j)).trans_le (r_half 0)
  have ht : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨N,hN⟩ := r_small zero_le_one he
    rw [one_mul] at hN
    filter_upwards [eventually_ge_atTop N] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_pos (hu _)]
    exact (r_anti (Nat.lt_succ_of_le hj)).trans hN
  let f := fun j => Q (u j) - Q 0
  have hlim (p) (hp : p ∈ K) : Tendsto (fun j => f j p) atTop (𝓝 0) := by
    have h := ((hc p hp).tendsto.comp ht).sub (tendsto_const_nhds (x := Q 0 p))
    simpa only [f,LinearMap.sub_apply,Function.comp_def,sub_self] using h
  have hmem : ∀ᶠ j in atTop, f j ∈ Submodule.span ℝ (DualFace K R) :=
    Eventually.of_forall fun j => Submodule.sub_mem _
      (Submodule.subset_span (hf (u j) (hu j).le (hv j)))
      (Submodule.subset_span (hf 0 le_rfl (by norm_num)))
  have hn (j) (p) (hp : p ∈ K) : 0 ≤ R p + f j p := by
    rw [show f j = Q (u j) - Q 0 from rfl,LinearMap.sub_apply]
    linarith only [hb p hp,(hf _ (hu j).le (hv j) p hp).1]
  obtain ⟨j,hj⟩ := (hs.eventual hk hlim hmem hn).exists
  obtain ⟨p,hp,hz,he,hpos⟩ := ha (u j) (hu j) (hv j)
  apply hpos.ne'
  apply (hj p hp).mp
  rw [show f j = Q (u j) - Q 0 from rfl,LinearMap.sub_apply,hz,he]
  ring

end TangentChains
