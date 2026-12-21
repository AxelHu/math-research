import GaussianPins.ExactPins.Cone
import GaussianPins.ExactPins.Plan

/-! The bright system retains the old net and acquires a nonzero
Fourier coefficient by geometric concentration of its new digits. -/
noncomputable section
namespace ExactPins.Plan
open GaussianPins GaussianPins.Thin Complex Metric MeasureTheory Measure Set

variable (p : Plan)

lemma net : (p.sys true).Net (denom*((p.m:ℝ)/2)) := by
  have hold := bright_net (h:=H) (le_refl H) p.wide
    (show H≤p.m by have := p.narrow; omega) p.base p.large
  intro v
  obtain ⟨i,hi⟩ := hold v
  refine ⟨Fin.castAdd p.n i,?_⟩
  intro t ht
  obtain ⟨j,hj⟩ := hi t ht
  refine ⟨Fin.castAdd p.n j,?_⟩
  change |t-(project v (p.digit true _) - project v (p.digit true _))|≤_
  rw [digit_bank,digit_bank]
  exact hj

lemma center_bound (i : Fin p.n) :
    ‖p.digit true (Fin.natAdd (count p.m H) i)‖≤‖p.b‖/6 := by
  rw [digit_center,norm_mul,norm_real,Real.norm_of_nonneg (factor_pos _).le,p.base]
  have he : denom*(p.r:ℝ)≤p.m := by
    unfold denom
    exact_mod_cast p.small
  refine (mul_le_mul_of_nonneg_left (core_bd p.fit i) (factor_pos true).le).trans ?_
  change denom*(2*(p.r:ℝ))≤25*(p.m:ℝ)/6
  linarith [show (0:ℝ)≤p.m by positivity]

lemma factors [NeZero p.size] (j : ℕ) :
    (p.sys true).digitMoment ((p.sys true).b⁻¹^j)≠0 := by
  apply symbol_nonzero
  cases j with
  | zero =>
    have h (i : Fin p.size) := wave_lattice (p.digit_lattice true i)
    change (∑ i, wave ((p.b⁻¹^0)*p.digit true i).re)≠0
    simpa [h] using (show (p.size:ℂ)≠0 by exact_mod_cast NeZero.ne p.size)
  | succ j =>
    change (∑ i, wave (p.b⁻¹^(j+1)*p.digit true i).re)≠0
    exact majority _ p.many (fun i => wave_norm _)
      (fun i => center_half (p.large.trans_eq p.base.symm) (p.center_bound i) j)

theorem singular [NeZero p.size] {v : Circle} (hv : v∈recurrent (p.sys true).unit p.N) :
    (p.sys true).natural.map (project v) ⟂ₘ volume :=
  (p.sys true).singular_of_moment p.lat (p.digit_lattice true)
    ((p.sys true).moment_of_factors p.factors) hv

theorem interval [NeZero p.size] (v : Circle) :
    ∃ c : ℝ, Icc (c-denom*((p.m:ℝ)/2)) (c+denom*((p.m:ℝ)/2)) ⊆
      project v '' (p.sys true).attractor ∩ ((p.sys true).natural.map (project v)).support := by
  obtain ⟨c,hc⟩ := (p.sys true).intervals p.net v
  exact ⟨c,subset_inter hc (hc.trans ((p.sys true).subset_support v))⟩

end ExactPins.Plan
