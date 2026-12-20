import TangentChains.Average
import ChainOptima.Obstruction.Weights

/-! Instability supplies genuinely small perturbations on the whole
ambient space. Lift them to supporting forms of the perturbed maxima. -/

noncomputable section
namespace TangentChains.Reduction

open ChainOptima.Obstruction Filter Topology
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem perturbations (hr : ∀ p ∈ K, 0 ≤ R p) (hs : ¬Stable K R) :
    ∃ (f : ℕ → E →ₗ[ℝ] ℝ) (x : ℕ → E),
      (∀ p, Tendsto (fun j => f j p) atTop (𝓝 0)) ∧
      (∀ j, f j ∈ Submodule.span ℝ (DualFace K R)) ∧
      (∀ j, ∀ p ∈ K, 0 ≤ R p + f j p) ∧
      (∀ j, x j ∈ K) ∧ (∀ j, 0 < R (x j)) ∧ (∀ j, R (x j) + f j (x j) = 0) := by
  have hv (j : ℕ) : ∃ (f : E →ₗ[ℝ] ℝ) (x : E),
      ‖LinearMap.toContinuousLinearMap f‖ < r j ∧
      f ∈ Submodule.span ℝ (DualFace K R) ∧ (∀ p ∈ K, 0 ≤ R p + f p) ∧
      x ∈ K ∧ 0 < R x ∧ R x + f x = 0 := by
    by_contra h
    apply hs
    refine ⟨r j,r_pos j,?_⟩
    intro f hf hn hu x hx
    constructor
    · intro he
      exact (hr _ hx).eq_or_lt.elim Eq.symm fun hp => (h ⟨f,x,hn,hf,hu,hx,hp,he⟩).elim
    intro hz
    rw [face_span_zero hf hx hz,hz,add_zero]
  choose f x hf hm hu hx hp he using hv
  refine ⟨f,x,?_,hm,hu,hx,hp,he⟩
  intro p
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := r_small (norm_nonneg p) hε
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [dist_zero_right]
  refine ((LinearMap.toContinuousLinearMap (f j)).le_opNorm p).trans_lt ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((hf j).le.trans (r_anti.antitone hj)) (norm_nonneg _)).trans_lt hN

theorem lift_contacts [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (hs : ¬Stable K R) :
    ∃ (a : ℕ → ι → ℝ) (q : ℕ → E →ₗ[ℝ] ℝ) (x : ℕ → E),
      (∀ j, a j ∈ stdSimplex ℝ ι) ∧ (∀ j, q j ∈ DualFace K R) ∧
      (∀ p, Tendsto (fun j => q j p - average F (a j) p) atTop (𝓝 0)) ∧
      (∀ j, x j ∈ K) ∧ (∀ j, 0 < R (x j)) ∧
      (∀ j, q j (x j) = 0) ∧ (∀ j, average F (a j) (x j) = R (x j)) := by
  obtain ⟨f,x,ht,hf,hu,hx,hp,he⟩ := perturbations hr hs
  choose a ha hb using fun j => support_average hc hm (hu j)
  let q (j : ℕ) := average F (a j) + f j
  have hv (j : ℕ) (p : E) (hp : p ∈ K) (hh : R p + f j p = 0) :
      q j p = 0 ∧ average F (a j) p = R p := by
    have h1 : 0 ≤ average F (a j) p + f j p := hb j p hp
    have h2 := average_le (ha j) hm hp
    change average F (a j) p + f j p = 0 ∧ _
    constructor <;> linarith only [h1,h2,hh]
  refine ⟨a,q,x,ha,?_,?_,hx,hp,fun j => (hv j _ (hx j) (he j)).1,
    fun j => (hv j _ (hx j) (he j)).2⟩
  · intro j p hp'
    refine ⟨hb j _ hp',fun hz => (hv j p hp' ?_).1⟩
    rw [face_span_zero (hf j) hp' hz,hz,add_zero]
  intro p
  simpa only [q,LinearMap.add_apply,add_sub_cancel_left] using ht p

end TangentChains.Reduction
