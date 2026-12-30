module

public import PriceHull.Metric

/-!
# Flatness from distances to a complete affine plane

This argument uses no comparison assertion about distances inside the cone.
The reflection step forces exact distances to all ground points. A secant
through two unequal-height model points then provides the reverse bound.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull

open Set Filter Topology

variable {E F X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace X]

structure ConeData (E F X : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MetricSpace X] where
  cn : CN X
  base : E → X
  iso : Isometry base
  apex : X
  plane : E →ₗᵢ[ℝ] F
  top : F
  data : ∀ e, dist apex (base e) = dist top (plane e)

variable (D : ConeData E F X)

def ray (a : E) (s : ℝ) := D.cn.join (D.base a) D.apex s

def model (a : E) (s : ℝ) := bary (D.plane a) D.top s

private theorem ray_upper (a e : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (ray D a s) (D.base e) ^ 2 ≤ dist (model D a s) (D.plane e) ^ 2 := by
  unfold ray model
  rw [bary_sq, D.plane.isometry.dist_eq, dist_comm (D.plane a) D.top, ← D.data, ← D.data]
  have h := D.cn.upper (D.base a) D.apex (D.base e) s hs
  rw [D.iso.dist_eq, dist_comm (D.base a) D.apex] at h
  exact h

theorem ray_ground (a e : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (ray D a s) (D.base e) = dist (model D a s) (D.plane e) := by
  let e' := (2 : ℝ) • a - e
  let y := ray D a s
  let z := model D a s
  have hhalf : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hem : bary e e' (1/2) = a := by unfold bary e'; module
  have hepm : bary (D.plane e) (D.plane e') (1/2) = D.plane a := by
    unfold bary e'
    rw [map_sub, map_smul]
    module
  have haz : dist y (D.base a) = dist z (D.plane a) := by
    unfold y z ray model
    rw [D.cn.start _ _ hs, bary_start _ _ hs, dist_comm (D.base a) D.apex,
      D.data, dist_comm D.top]
  have hi := D.cn.upper (D.base e) (D.base e') y (1/2) hhalf
  rw [D.cn.flat D.iso _ _ hhalf, hem, D.iso.dist_eq, dist_comm _ y,
    dist_comm (D.base e) y, dist_comm (D.base e') y, haz] at hi
  have he := bary_sq (D.plane e) (D.plane e') z (1/2)
  rw [hepm, D.plane.isometry.dist_eq, dist_comm _ z, dist_comm (D.plane e) z,
    dist_comm (D.plane e') z] at he
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change dist y (D.base e) ^ 2 = dist z (D.plane e) ^ 2
  have h' : dist y (D.base e') ^ 2 ≤ dist z (D.plane e') ^ 2 := ray_upper D a e' hs
  exact le_antisymm (ray_upper D a e hs) (by linarith)

theorem ray_pair_upper (a b : E) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (ray D a s) (ray D b t) ≤ dist (model D a s) (model D b t) := by
  have hu := D.cn.upper (D.base b) D.apex (ray D a s) t ht
  have hp : dist D.apex (ray D a s) = dist D.top (model D a s) := by
    unfold ray model
    rw [dist_comm, D.cn.finish _ _ hs, dist_comm D.top, bary_finish _ _ hs,
      dist_comm (D.base a) D.apex, D.data, dist_comm D.top]
  rw [dist_comm (D.base b) _, ray_ground D _ _ hs, hp,
    dist_comm (D.base b) D.apex, D.data] at hu
  rw [dist_comm _ (D.plane b), dist_comm D.top (D.plane b), ← bary_sq] at hu
  rw [dist_comm, dist_comm (model D a s)]
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hu


private theorem secant (a b : E) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hlt : t < s) :
    dist (model D a s) (model D b t) ≤ dist (ray D a s) (ray D b t) := by
  let e := (s-t)⁻¹ • (s • ((1-t) • b) - t • ((1-s) • a))
  have he : (s-t) • D.plane e =
      s • ((1-t) • D.plane b) - t • ((1-s) • D.plane a) := by
    unfold e
    rw [map_smul, smul_inv_smul₀ (sub_ne_zero.mpr hlt.ne'), map_sub]
    simp only [map_smul]
  have h₁ : (s-t) • (model D a s - D.plane e) =
      s • (model D a s - model D b t) := by
    rw [smul_sub, he]
    unfold model bary
    module
  have h₂ : (s-t) • (model D b t - D.plane e) =
      t • (model D a s - model D b t) := by
    rw [smul_sub, he]
    unfold model bary
    module
  have h₃ := congrArg (fun x : F => ‖x‖) h₁
  have h₄ := congrArg (fun x : F => ‖x‖) h₂
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, abs_of_nonneg ht.1,
    abs_of_pos (sub_pos.mpr hlt)] at h₃ h₄
  simp only [← dist_eq_norm] at h₃ h₄
  have h := dist_triangle (ray D a s) (ray D b t) (D.base e)
  rw [ray_ground D a e hs, ray_ground D b e ht] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hlt.le)]

private theorem model_speed (b : E) {s t : ℝ} (hst : t ≤ s) :
    dist (model D b s) (model D b t) = (s-t) * dist (D.base b) D.apex := by
  rw [dist_comm (D.base b) D.apex, D.data, dist_eq_norm, dist_eq_norm,
    show model D b s - model D b t = (s-t) • (D.top - D.plane b) by
      unfold model bary; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]

private theorem parallel (a b : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (model D a s) (model D b s) ≤ dist (ray D a s) (ray D b s) := by
  rcases hs.1.eq_or_lt with he|hp
  · subst s
    simp [model, bary, ray, D.cn.zero, D.iso.dist_eq, D.plane.isometry.dist_eq]
  let c := dist (ray D a s) (ray D b s)
  let d := dist (D.base b) D.apex
  have lim : Tendsto (fun t => c + 2 * (s-t) * d) (𝓝[<] s) (𝓝 c) := by
    simpa using (show Continuous (fun t : ℝ => c + 2 * (s-t) * d) by fun_prop).continuousWithinAt
      (x := s) (s := Iio s) |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT hp] with t ht
  have hit : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hs.2⟩
  have h₁ := dist_triangle (model D a s) (model D b t) (model D b s)
  rw [dist_comm (model D b t) _, model_speed D b ht.2.le] at h₁
  have h₂ := dist_triangle (ray D a s) (ray D b s) (ray D b t)
  have h₃ : dist (ray D b s) (ray D b t) = (s-t) * d := by
    rw [ray, ray, D.cn.speed _ _ _ _ hs hit, abs_of_pos (sub_pos.mpr ht.2)]
  rw [h₃] at h₂
  change dist (model D a s) (model D b s) ≤ c + 2 * (s-t) * d
  unfold c d at *
  linarith [secant D a b hs hit ht.2]

theorem ray_pair (a b : E) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (ray D a s) (ray D b t) = dist (model D a s) (model D b t) := by
  refine le_antisymm (ray_pair_upper D a b hs ht) ?_
  rcases lt_trichotomy t s with h|rfl|h
  · exact secant D a b hs ht h
  · exact parallel D a b hs
  · rw [dist_comm (model D a s), dist_comm (ray D a s)]
    exact secant D b a ht hs h

end PhasePrices.Hull
