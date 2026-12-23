import CutOverlaps.PacketGainBlDivide

/-! Only the maximum principle on an annulus is needed to
transport a lower norm witness. Moving by one disk doubles
the exponent and does not require the witness to be real. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}

variable {k : ℕ}

theorem Bounded.annulus (hf : Bounded f c r A)
    (hr : 0 < r)
    (inner : ∀ z, dist z c ≤ r → (2:ℝ)^(2*k) * ‖f z‖ ≤ A)
    (hw : r < dist w c) (outer : dist w c ≤ 2*r) :
    ‖f w / (w-c)^k‖ ≤ A/(4*r)^k := by
  let U := {x : ℂ | r < dist x c ∧ dist x c < 4*r}
  have op : IsOpen U := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have bounded : Bornology.IsBounded U := isBounded_ball.subset
    (show U ⊆ ball c (4*r) from fun _ hx => hx.2)
  have cl : closure U ⊆ {x : ℂ | r ≤ dist x c ∧ dist x c ≤ 4*r} :=
    closure_minimal (fun _ hx => ⟨hx.1.le,hx.2.le⟩)
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  have zero : ∀ z ∈ closure U, z - c ≠ 0 := by
    intro z hz
    exact sub_ne_zero.mpr (dist_pos.mp (hr.trans_le (cl hz).1))
  have incl : closure U ⊆ closedBall c (16*r) := fun z hz =>
    mem_closedBall.mpr ((cl hz).2.trans (by linarith only [hr]))
  have good : DifferentiableOn ℂ (fun z => f z / (z-c)^k) (closure U) :=
    (hf.smooth.mono incl).div ((differentiableOn_id.sub_const _).pow _)
      (fun z hz => pow_ne_zero _ (zero z hz))
  apply Complex.norm_le_of_forall_mem_frontier_norm_le bounded
    ⟨good.mono subset_closure,good.continuousOn⟩ _
    (subset_closure (show w ∈ U from ⟨hw,by linarith only [outer,hr]⟩))
  intro z hz
  rw [op.frontier_eq] at hz
  obtain ⟨inside,outside⟩ := hz
  rw [norm_div,norm_pow,←dist_eq_norm]
  by_cases edge : dist z c ≤ r
  · have eq := le_antisymm edge (cl inside).1
    rw [eq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have small := inner z edge
    rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at small
    rw [mul_pow,←mul_assoc,mul_comm ‖f z‖]
    exact mul_le_mul_of_nonneg_right small (by positivity)
  have eq : dist z c = 4*r := le_antisymm (cl inside).2
    (le_of_not_gt fun h => outside ⟨not_le.mp edge,h⟩)
  rw [eq]
  exact div_le_div_of_nonneg_right (hf.bound _ (incl inside)) (by positivity)

end DistinctPressure.PacketGain.Localization
