import CutOverlaps.SegmentPeak

/-! Quantitative continuation from any fixed real interval.
The integer precision loss is uniform over the entire bounded
holomorphic family, including all word lengths. -/

noncomputable section
open Set Metric Filter Topology
namespace CutOverlaps.Segment
open Components Phase Zeros

variable {I : Set ℝ} {U V : Set ℂ} {F : ℂ → ℂ} {r : ℝ} {n : ℕ}

theorem interval_piece (inter : (interior I).Nonempty) (pos : 0 < r) :
    ∃ u ∈ I, ∃ δ ∈ Ioc (0:ℝ) r, Icc u (u+δ) ⊆ I := by
  obtain ⟨u,hu⟩ := inter
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  refine ⟨u,interior_subset hu,min r (d/2),⟨lt_min pos (by positivity),min_le_left _ _⟩,?_⟩
  intro x hx
  apply sub
  rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith only [hx.2,min_le_right r (d/2),hd]

theorem initial_rank (b : ℕ) (positive : 0 < n) {z : ℂ} (big : period n < ‖F z‖) :
    (2:ℝ)^b ≤ (2:ℝ)^((b+1)*n) * ‖F z‖ := by
  have le : b+n ≤ (b+1)*n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right b positive) _
  calc
    _ = (2:ℝ)^(b+n) * period n := by
      rw [period,tolerance_cost,Nat.cast_add,tolerance,
        show -((n:ℝ)-(b+n)) = b by ring,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) le) big.le
      (period_pos _).le (by positivity)

theorem excessive (positive : 0 < n) {y : ℝ} {C : ℕ} (large : 1 ≤ (2:ℝ)^(C*n) * y)
    (tiny : y ≤ period ((C+1)*n)) : False := by
  have h := large.trans (mul_le_mul_of_nonneg_left tiny (by positivity))
  rw [add_mul,one_mul,period,tolerance_cost,Nat.cast_add,add_sub_cancel_left,
    tolerance_nat] at h
  exact (pow_lt_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) positive.ne').not_ge h

theorem propagate (compact : IsCompact U) (conn : IsPreconnected U)
    (room : U ⊆ interior V) (inter : (interior I).Nonempty)
    (inside : Lift.line I ⊆ U) (b : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → ∀ F : ℂ → ℂ, Bounded V F ((2:ℝ)^b) →
      (∀ t ∈ I, ‖F t‖ ≤ period (K*n)) → ∀ z ∈ U, ‖F z‖ ≤ period n := by
  have live := (Lift.line_live (inter.mono interior_subset)).mono inside
  obtain ⟨r,a,Y,data⟩ := layout compact conn live room
  obtain ⟨u,hu,δ,seg,sub⟩ := interval_piece inter data.radius
  have center : (u:ℂ) ∈ U := inside ⟨u,hu,rfl⟩
  obtain ⟨L,price⟩ := to_dyadic (cost δ)
  let C := (2*L+5)*a*(b+1)
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro n positive F bound small z hz
  by_contra! large
  have rank := initial_rank b positive large
  have pos := Nat.mul_pos (Nat.succ_pos b) positive
  have seed : Peak F ((2:ℝ)^b) r z ((b+1)*n) :=
    ⟨z,mem_closedBall_self data.radius.le,rank⟩
  have peak := (data.transfer _ hz _ center).forward _ _ bound _ pos seed
  obtain ⟨t,ht,high⟩ := real_peak data.radius data.small (data.room _ center) bound
    (Nat.mul_pos data.cost pos) peak seg price
  have one : 1 ≤ (2:ℝ)^(C*n) * ‖F t‖ := by
    unfold C
    rw [mul_assoc,mul_assoc]
    exact (one_le_pow₀ (by norm_num)).trans high
  exact excessive positive one (small t (sub ht))

end CutOverlaps.Segment
