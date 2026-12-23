import DistinctPressure.DirectObservation
import Mathlib.Analysis.RCLike.Lemmas

/-! Two real readouts per complex observation. Restriction of
scalars lets us use the real chord estimate without asserting a
mean-value identity for complex functions. -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜] {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]

def coord (n : ℕ) : 𝕜 →L[ℝ] ℝ :=
  if n % 2 = 0 then RCLike.reCLM else RCLike.imCLM

theorem coord_bound (n : ℕ) (z : 𝕜) : ‖coord n z‖ ≤ ‖z‖ := by
  unfold coord
  split
  · exact RCLike.abs_re_le_norm z
  exact RCLike.abs_im_le_norm z

theorem uniform_finite_observations {X : Type*} [TopologicalSpace X]
    [FiniteDimensional 𝕜 P] (K : Set X) (hk : IsCompact K)
    (F : ℕ → X → P → 𝕜) (D : ℕ → X → P → P →L[𝕜] 𝕜)
    {R : ℝ} (hr : 0 < R)
    (hd : ∀ j x, x ∈ K → ∀ p, ‖p‖ < R → HasFDerivAt (F j x) (D j x p) p)
    (hc : ∀ j x, x ∈ K → ∀ u : P, ContinuousAt
      (fun z : (X × P) × P => D j z.1.1 z.2 z.1.2) ((x,u),0))
    (hsep : ∀ x ∈ K, ∀ u : P, u ≠ 0 → ∃ j, D j x 0 u ≠ 0) :
    ∃ (n : ℕ) (r : ℝ), 0 < r ∧ ∀ x ∈ K, ∀ p q : P, ‖p‖ < r → ‖q‖ < r →
      ∃ j ≤ n, r * ‖q - p‖ ≤ ‖F j x q - F j x p‖ := by
  letI := NormedSpace.restrictScalars ℝ 𝕜 P
  letI : IsScalarTower ℝ 𝕜 P := .restrictScalars _ _ _
  letI := FiniteDimensional.trans ℝ 𝕜 P
  let f := fun (j : ℕ) x => coord j ∘ F (j/2) x
  let d := fun (j : ℕ) x y => (coord j).comp ((D (j/2) x y).restrictScalars ℝ)
  have sep : ∀ x ∈ K, ∀ u : P, u ≠ 0 → ∃ j, d j x 0 u ≠ 0 := by
    intro x hx u hu
    obtain ⟨j,hj⟩ := hsep x hx u hu
    by_contra! h
    refine hj (RCLike.ext ?_ ?_)
    · have a := h (2*j)
      change coord (2*j) (D (2*j/2) x 0 u) = 0 at a
      rw [coord,if_pos (by omega),show 2*j/2 = j by omega] at a
      simpa only [map_zero] using a
    have b := h (2*j+1)
    change coord (2*j+1) (D ((2*j+1)/2) x 0 u) = 0 at b
    rw [coord,if_neg (by omega),show (2*j+1)/2 = j by omega] at b
    simpa only [map_zero] using b
  obtain ⟨n,r,pos,H⟩ := DistinctPressure.uniform_finite_observations K hk f d hr
    (fun j x hx p hp => (coord j).hasFDerivAt.comp p ((hd (j/2) x hx p hp).restrictScalars ℝ))
    (fun j x hx u => (coord j).continuous.continuousAt.comp (hc (j/2) x hx u)) sep
  refine ⟨n/2,r,pos,?_⟩
  intro x hx p q hp hq
  obtain ⟨j,hj,diff⟩ := H x hx p q hp hq
  refine ⟨j/2,by omega,diff.trans ?_⟩
  simpa only [f,Function.comp_apply,map_sub] using coord_bound j (F (j/2) x q - F (j/2) x p)

end CutOverlaps.History.Direct
