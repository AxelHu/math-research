import SmoothImages.Renyi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

open Filter Topology Set

/-- On a ray, the differential entropy inequality bounds the endpoint.
Scaling the ray before applying this lemma treats the two signs identically. -/
theorem ray_bound {f f' : ℝ → ℝ} {V : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (h0 : f 0 = 0) (he : ∀ s ∈ Ioc (0 : ℝ) 1, s * f' s - f s ≤ V * s ^ 2) :
    f 1 ≤ f' 0 + V := by
  let g (s : ℝ) := f s / s - V * s
  let g' (s : ℝ) := (f' s * s - f s) / s ^ 2 - V
  have hg (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : HasDerivAt g (g' s) s := by
    have hi : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id' s
    have hx := ((hf s).div hi hs.1.ne').sub (hi.const_mul V)
    simpa only [g, g', Pi.div_def, Pi.sub_def, mul_one] using hx
  have ha : AntitoneOn g (Ioc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have hs' : s ∈ Ioc (0 : ℝ) 1 := interior_subset hs
    dsimp [g']
    rw [sub_nonpos, div_le_iff₀ (pow_pos hs'.1 2), mul_comm (f' s)]
    exact he s hs'
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (f' 0)) := by
    have h₁ := ((hf 0).tendsto_slope_zero).mono_left (nhdsGT_le_nhdsNE 0)
    have h₂ : Tendsto (fun t : ℝ => V * t) (𝓝[>] 0) (𝓝 (V * 0)) :=
      tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [g, h0, smul_eq_mul, zero_add, sub_zero, mul_zero, div_eq_inv_mul] using
      h₁.sub h₂
  have hh : g 1 ≤ f' 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with s hs hs'
    exact ha ⟨hs, hs'.le⟩ ⟨zero_lt_one, le_rfl⟩ hs'.le
  simpa only [g, div_one, mul_one, sub_le_iff_le_add] using hh

/-- The entropy functional of a positive observable on a finite probability space. -/
def functional (p W : ι → ℝ) : ℝ :=
  (∑ i, p i * (W i * log (W i))) - (∑ i, p i * W i) * log (∑ i, p i * W i)

def mgf (p X : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, p i * exp (u * X i)

def first (p X : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, p i * (exp (u * X i) * X i)

variable {p X : ι → ℝ}

theorem mgf_pos (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (X : ι → ℝ) (u : ℝ) :
    0 < mgf p X u := by
  have hne : Nonempty ι := by
    by_contra! hempty
    simp at hs
  exact Finset.sum_pos (fun i _ => mul_pos (hp i) (exp_pos _)) Finset.univ_nonempty

theorem mgf_deriv (p X : ι → ℝ) (u : ℝ) : HasDerivAt (mgf p X) (first p X u) u := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [one_mul] using (((hasDerivAt_id' u).mul_const (X i)).exp.const_mul (p i))

theorem functional_mgf (p X : ι → ℝ) (u : ℝ) :
    functional p (fun i => exp (u * X i)) = u * first p X u - mgf p X u * log (mgf p X u) := by
  simp only [functional, first, mgf, log_exp, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end SmoothImages
