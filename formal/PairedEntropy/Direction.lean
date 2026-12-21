import PairedEntropy.Nonempty

/-! Actual sphere and spatial cube representatives. The angular normal bound follows from unit length. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {E I K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sphere_normal {w y : E} {M u B N : ℝ} (hw : ‖w‖ = 1) (hy : ‖y‖ ≤ M)
    (hu : 0 < u) (hb : 0 ≤ B) (hs : ‖w + u • y‖ = 1) (hr : B*u*M^2 ≤ 2*N) :
    B*|⟪w,y⟫| ≤ N := by
  have h := norm_add_sq_real w (u • y)
  rw [hs, hw, real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu] at h
  have ht : 2*⟪w,y⟫ = -(u*‖y‖^2) := by
    apply mul_left_cancel₀ hu.ne'
    linarith only [h]
  have he := congrArg abs ht
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_neg,
    abs_of_nonneg (mul_nonneg hu.le (sq_nonneg ‖y‖))] at he
  have hj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    (mul_nonneg hb hu.le)
  linarith only [hr,hj,congrArg (fun a : ℝ => B*a) he]

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The vectors x and y are in the units of the two parent cells. The second
coordinate is the normalized difference (w'−w)/u, with w' a unit vector.
The separate offsets allow the spatial origin and the pin direction to vary. -/
structure Vectors (S : Finset I) (T : Finset K) (d : ℕ) (M P N B : ℝ) where
  x : I → Euclid d
  y : K → Euclid d
  w : Euclid d
  u : ℝ
  shiftX : Fin d → ℝ
  shiftY : Fin d → ℝ
  left : Set.InjOn (fun i => squareCode shiftX B (x i)) ↑S
  right : Set.InjOn (fun j => squareCode shiftY B (y j)) ↑T
  positive : 0 < u
  fine : B*u*M^2 ≤ 2*N
  unit : ‖w‖ = 1
  spatial : ∀ i ∈ S, ‖x i‖ ≤ M ∧ B*|⟪w,x i⟫| ≤ N
  angular : ∀ j ∈ T, ‖y j‖ ≤ M ∧ ‖w + u • y j‖ = 1
  mixed : ∀ i ∈ S, ∀ j ∈ T, B*|⟪x i,y j⟫| ≤ P

theorem vectors_count {S : Finset I} {T : Finset K} {n : ℕ} {M P N B : ℝ}
    (hs : S.Nonempty) (ht : T.Nonempty) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hn : 0 ≤ N) (hb : 1 ≤ B) (V : Vectors S T (n+1) M P N B) :
    size S * size T ≤ boxCost n M P N * B^n := by
  rw [size_exact hs,size_exact ht]
  have h := zero_le_one.trans hb
  have D : Pairing ⊤ S T V.x V.y M P B :=
    ⟨fun _ hi => ⟨Submodule.mem_top,(V.spatial _ hi).1⟩,
      fun _ hj => ⟨Submodule.mem_top,(V.angular _ hj).1⟩,V.mixed⟩
  exact tangent_count finrank_euclideanSpace_fin hs ht hm hp hn hb D
    (euclidean_grid h _ V.left) (euclidean_grid h _ V.right) V.w V.unit
    (fun _ hi => (V.spatial _ hi).2) (fun _ hj => sphere_normal V.unit (V.angular _ hj).1
      V.positive h (V.angular _ hj).2 V.fine)

end PairedEntropy
