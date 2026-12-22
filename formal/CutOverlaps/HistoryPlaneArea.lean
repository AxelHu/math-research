import CutOverlaps.HistoryPlaneSignal

/-! A single positive angular tolerance suffices for every rotated
and rescaled copy of the reference triangle. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open Step

theorem det_mul (u v c : ℂ) :
    detPlane (u*c) (v*c) = detPlane u v * ‖c‖ ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [detPlane,Complex.mul_re,Complex.mul_im]
  ring

theorem det_window (ne : μ.im ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v : ℂ, dist u 1 ≤ ε → dist v μ ≤ ε →
      |μ.im| / 2 ≤ |detPlane u v| := by
  have cont : Continuous (fun p : ℂ × ℂ => |detPlane p.1 p.2|) := by
    unfold detPlane
    fun_prop
  have gap : |μ.im|/2 < |detPlane 1 μ| := by
    simpa [detPlane] using half_lt_self (abs_pos.mpr ne)
  have nh := (cont.continuousAt (x := (1,μ))).preimage_mem_nhds (lt_mem_nhds gap)
  obtain ⟨r,hr,cover⟩ := Metric.mem_nhds_iff.mp nh
  refine ⟨r/2,half_pos hr,fun u v hu hv => ?_⟩
  have mem : (u,v) ∈ ball ((1:ℂ),μ) r := by
    rw [mem_ball,Prod.dist_eq]
    exact lt_of_le_of_lt (max_le hu hv) (half_lt_self hr)
  exact le_of_lt (cover mem)

theorem area_stable (ne : μ.im ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v c : ℂ, c ≠ 0 →
      ‖u-c‖ ≤ ε * ‖c‖ → ‖v-μ*c‖ ≤ ε * ‖c‖ →
      |μ.im| / 2 * ‖c‖ ^ 2 ≤ |detPlane u v| := by
  obtain ⟨ε,pos,window⟩ := det_window ne
  refine ⟨ε,pos,fun u v c nc first second => ?_⟩
  have ratio (x y : ℂ) (h : ‖x-y*c‖ ≤ ε * ‖c‖) : dist (x / c) y ≤ ε := by
    rw [dist_eq_norm,div_sub' nc,norm_div,div_le_iff₀ (norm_pos_iff.mpr nc)]
    simpa only [mul_comm] using h
  have low := window (u/c) (v/c) (ratio u 1 (by rwa [one_mul])) (ratio v μ second)
  apply (mul_le_mul_of_nonneg_right low (sq_nonneg _)).trans_eq
  rw [← abs_of_nonneg (sq_nonneg ‖c‖),← abs_mul,← det_mul,div_mul_cancel₀ _ nc,
    div_mul_cancel₀ _ nc]

end CutOverlaps.History.Plane
