import Annulus
import OrbitAvoidance

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

open Filter Topology

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def product (T : I → V →ₗ[ℝ] V) : List I → V →ₗ[ℝ] V
  | [] => LinearMap.id
  | i :: tail => (T i).comp (product T tail)

theorem product_inv {T : I → V →ₗ[ℝ] V} {X : Set V} (inv : ∀ i, Set.MapsTo (T i) X X)
    (w : List I) : Set.MapsTo (product T w) X X := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons i w ih => exact fun _ hx => inv i (ih hx)

/-- The projective closure contains a map of rank one. A simple dominant
    eigenvalue of one product supplies this via suitably scaled even powers. -/
def RankOneLimit (T : I → V →ₗ[ℝ] V) : Prop :=
  ∃ (w : ℕ → List I) (c : ℕ → ℝ) (f : V →ₗ[ℝ] ℝ) (z : V),
    (∀ n, 0 < c n) ∧ f ≠ 0 ∧ z ≠ 0 ∧
    ∀ x, Tendsto (fun n => c n • product T (w n) x) atTop (𝓝 (f x • z))

variable [FiniteDimensional ℝ V]

theorem Annulus.compact {X : Set V} (h : Annulus X) : IsCompact X := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨_,L,_,b⟩ := h.bounds
  apply (isCompact_closedBall (0:V) L).of_isClosed_subset h.closed
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (b x hx).2

theorem actual_limit {X : Set V} (h : Annulus X)
    {T : I → V →ₗ[ℝ] V} (inv : ∀ i, Set.MapsTo (T i) X X)
    (hs : Strong T) (pr : RankOneLimit T) :
    ∃ (f : V →ₗ[ℝ] ℝ) (v : V), f ≠ 0 ∧ v ≠ 0 ∧
        Set.MapsTo (f.smulRight v) X X := by
  obtain ⟨w,c,f,z,hc,hf,hz,lim⟩ := pr
  obtain ⟨u,hu⟩ := h.nonempty
  obtain ⟨x,hx,hx'⟩ := hs.avoid_kernel inv hu (h.nonzero hu) hf
  obtain ⟨y,hy,j,hj,ht⟩ := h.compact.tendsto_subseq
    (x := fun n => product T (w n) x) (fun n => product_inv inv (w n) hx)
  let a := ‖f x • z‖ / ‖y‖
  have ha : 0 < a := div_pos (norm_pos_iff.mpr (smul_ne_zero hx' hz))
    (norm_pos_iff.mpr (h.nonzero hy))
  have scalar : Tendsto (fun n => c (j n)) atTop (𝓝 a) := by
    have hr := ((lim x).comp hj.tendsto_atTop).norm.div ht.norm (norm_ne_zero_iff.mpr (h.nonzero hy))
    apply hr.congr'
    filter_upwards with n
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hc _)]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr
      (h.nonzero (product_inv inv _ hx)))
  refine ⟨f,a⁻¹ • z,hf,smul_ne_zero (inv_ne_zero ha.ne') hz,?_⟩
  intro t ht
  have hlim := (scalar.inv₀ ha.ne').smul ((lim t).comp hj.tendsto_atTop)
  rw [smul_comm a⁻¹ (f t) z] at hlim
  apply h.closed.mem_of_tendsto hlim
  filter_upwards with n
  simp only [Function.comp_apply, inv_smul_smul₀ (hc _).ne']
  exact product_inv inv _ ht

end Irreducible
end FlagRecovery.Barrier
