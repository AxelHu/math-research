import DependentRotations.WeakDisplacement

/-!
# Two displacements with close directions at separated scales
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def unitDirection (x : V) := ‖x‖⁻¹ • x

theorem unitDirection_norm {x : V} (hx : 0 < ‖x‖) : ‖unitDirection x‖ = 1 := by
  rw [unitDirection,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']

theorem scale_direction {x : V} (hx : 0 < ‖x‖) : ‖x‖ • unitDirection x = x :=
  smul_inv_smul₀ hx.ne' _

theorem direction_revisit [ProperSpace V] (x : ℕ → V)
    (hx : ∀ i, 0 < ‖x i‖) (ht : Tendsto (fun i => ‖x i‖) atTop (𝓝 0)) :
    ∃ i j, ‖x i‖ < 1/4 ∧ ‖x j‖ < ‖x i‖/4 ∧
      ‖unitDirection (x i) - unitDirection (x j)‖ < 1/4 := by
  have hs (i : ℕ) : unitDirection (x i) ∈ Metric.sphere (0 : V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,unitDirection_norm (hx i)]
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hs
  have ht' := ht.comp hφ.tendsto_atTop
  have hm := (Metric.tendsto_nhds.mp hz) (1/8) (by norm_num)
  obtain ⟨i,hi,hi'⟩ := (((tendsto_order.mp ht').2 (1/4) (by norm_num)).and hm).exists
  have hu : 0 < ‖x (φ i)‖/4 := by have := hx (φ i); positivity
  obtain ⟨j,hj,hj'⟩ := (((tendsto_order.mp ht').2 _ hu).and hm).exists
  refine ⟨φ i,φ j,hi,hj,?_⟩
  rw [← dist_eq_norm]
  apply lt_of_le_of_lt (dist_triangle_right _ _ z)
  exact (add_lt_add hi' hj').trans_eq (by norm_num)

theorem direction_round {x y : V} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hs : ‖y‖ < ‖x‖/4) (hd : ‖unitDirection x - unitDirection y‖ < 1/4) :
    ∃ k : ℕ, (k:ℝ) * ‖y‖ ≤ ‖x‖ ∧ ‖x - (k:ℝ) • y‖ < ‖x‖/2 := by
  let k := ⌊‖x‖ / ‖y‖⌋₊
  have hle : (k:ℝ) * ‖y‖ ≤ ‖x‖ := (le_div_iff₀ hy).mp (Nat.floor_le (by positivity))
  have hlt : ‖x‖ < ((k:ℝ)+1) * ‖y‖ :=
    (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one _)
  have he : x - (k:ℝ) • y = ‖x‖ • (unitDirection x - unitDirection y) +
      (‖x‖ - (k:ℝ) * ‖y‖) • unitDirection y := by
    rw [smul_sub,sub_smul,mul_smul,scale_direction hx,scale_direction hy]
    abel
  refine ⟨k,hle,?_⟩
  rw [he]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hx.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hle),unitDirection_norm hy]
  linarith [mul_lt_mul_of_pos_left hd hx]

end DependentRotations.Mixing
