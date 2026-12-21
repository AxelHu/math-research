import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Compactness.Compact

/-! The inverse bound on an enlargement follows from
injectivity and strict differentiability with nonzero derivative
on a compact set. The set need not be convex or connected. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Components

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {x a : 𝕜} {J : Set 𝕜}

def Nonsingular (f : 𝕜 → 𝕜) (J : Set 𝕜) :=
  ∀ x ∈ J, ∃ a, a ≠ 0 ∧ HasStrictDerivAt f a x

namespace Nonsingular

theorem diagonal (d : HasStrictDerivAt f a x) (nz : a ≠ 0) :
    ∃ C : ℝ, ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,x), dist z.1 z.2 ≤ C * dist (f z.1) (f z.2) := by
  obtain ⟨K,U,hU,lip⟩ := (d.to_localInverse nz).hasStrictFDerivAt.exists_lipschitzOnWith
  have localEq := d.eventually_left_inverse nz
  have hit : ∀ᶠ y in 𝓝 x, f y ∈ U := d.hasDerivAt.continuousAt hU
  refine ⟨K,?_⟩
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually (localEq.and hit),
    (continuous_snd.tendsto (x,x)).eventually (localEq.and hit)] with z p q
  have eq := lip.dist_le_mul _ p.2 _ q.2
  rw [p.1,q.1] at eq
  exact eq

omit [CompleteSpace 𝕜] in
theorem distinct {y : 𝕜} (dx : ContinuousAt f x) (dy : ContinuousAt f y) (ne : f x ≠ f y) :
    ∃ C : ℝ, ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,y), dist z.1 z.2 ≤ C * dist (f z.1) (f z.2) := by
  let C := (dist x y + 1) / dist (f x) (f y)
  have pos := dist_pos.mpr ne
  have lt : dist x y < C * dist (f x) (f y) := by
    unfold C
    rw [div_mul_cancel₀ _ pos.ne']
    exact lt_add_one _
  have g : ContinuousAt (fun z : 𝕜 × 𝕜 => C * dist (f z.1) (f z.2)) (x,y) :=
    continuousAt_const.mul ((dx.comp continuousAt_fst).dist (dy.comp continuousAt_snd))
  have h : ContinuousAt (fun z : 𝕜 × 𝕜 => dist z.1 z.2) (x,y) :=
    continuousAt_fst.dist continuousAt_snd
  exact ⟨C,(h.eventually_lt g lt).mono fun _ le => le.le⟩

theorem inverse (d : Nonsingular f J) (compact : IsCompact J) (inj : InjOn f J) :
    ∃ C : ℝ, ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ C * dist (f x) (f y) := by
  let bound := fun E : Set (𝕜 × 𝕜) =>
    ∃ C : ℝ, ∀ z ∈ E, dist z.1 z.2 ≤ C * dist (f z.1) (f z.2)
  suffices bound (J ×ˢ J) by
    obtain ⟨C,hC⟩ := this
    exact ⟨C,fun x hx y hy => hC (x,y) ⟨hx,hy⟩⟩
  apply (compact.prod compact).induction_on (p := bound)
  · exact ⟨1,fun _ hz => hz.elim⟩
  · rintro _ _ sub ⟨C,hC⟩
    exact ⟨C,fun _ hz => hC _ (sub hz)⟩
  · rintro _ _ ⟨C,c⟩ ⟨D,u⟩
    refine ⟨max C D,?_⟩
    rintro z (hz|hz)
    · exact (c _ hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    exact (u _ hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨a,nz,dx⟩ := d x hx
  obtain ⟨b,_,dy⟩ := d y hy
  have near : ∃ C : ℝ, ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,y),
      dist z.1 z.2 ≤ C * dist (f z.1) (f z.2) := by
    by_cases eq : x = y
    · subst y
      exact diagonal dx nz
    exact distinct dx.hasDerivAt.continuousAt dy.hasDerivAt.continuousAt (fun h => eq (inj hx hy h))
  obtain ⟨C,hC⟩ := near
  exact ⟨_,mem_nhdsWithin_of_mem_nhds hC,⟨C,fun _ h => h⟩⟩

end Nonsingular
end CutOverlaps.Components
