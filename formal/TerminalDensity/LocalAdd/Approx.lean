import TerminalDensity.Profile

/-! Uniform control of primitives and first-order errors at an individual base point. -/

open Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

/-- The primitives share a Lipschitz constant. Pointwise convergence on a
compact interval therefore controls the errors at all moving endpoints. -/
theorem prim_uniform {a b : ℝ} {A : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ n, Profile (A n)) (hf : Profile f)
    (hp : ∀ x ∈ Icc a b, Tendsto (fun n => prim (A n) x) atTop (𝓝 (prim f x))) :
    TendstoUniformlyOn (fun n => prim (A n)) (prim f) atTop (Icc a b) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε he x hx
  have hthird : 0 < ε / 3 := by linarith
  refine ⟨Metric.ball x (ε / 3),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hthird), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hp x hx) _ hthird] with n hn
  intro y hy
  have hxy : dist y x < ε / 3 := Metric.mem_ball.mp hy
  have hleft := hf.lip.dist_le_mul y x
  have hright := (ha n).lip.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul] at hleft hright
  rw [dist_comm x y] at hright
  change dist (prim (A n) x) (prim f x) < ε / 3 at hn
  rw [dist_comm] at hn
  apply lt_of_le_of_lt (dist_triangle4 _ (prim f x) (prim (A n) x) _)
  linarith only [hxy, hleft, hright, hn]

/-- A single derivative controls every offset of size at most twice the radius,
including zero and both endpoints of the closed interval. -/
theorem derivative_disk {F : ℝ → ℝ} {x l : ℝ} (hd : HasDerivAt F l x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ v : ℝ, |v| ≤ 2*r →
      |F (x+v) - F x - l*v| ≤ ε*r := by
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd).def (half_pos he)
  obtain ⟨d, hdpos, hclose⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨d / 3, by linarith, ?_⟩
  intro r _ hr v hv
  have hvd : dist v (0 : ℝ) < d := by
    rw [Real.dist_eq, sub_zero]
    linarith
  have hlocal := hclose hvd
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm v l] at hlocal
  calc
    _ ≤ ε / 2 * |v| := hlocal
    _ ≤ ε / 2 * (2*r) := mul_le_mul_of_nonneg_left hv (half_pos he).le
    _ = _ := by ring

end TerminalDensity.LocalAdd
