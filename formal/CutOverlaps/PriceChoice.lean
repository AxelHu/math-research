import CutOverlaps.ScaleWindow

/-! Simultaneous constants. The connected carrier can be larger
than the compact set on which contractions are evaluated. -/

noncomputable section
open Set MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.TestGeometry
open Components Angles Phase Amplitude

variable {𝕜 A : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {x : 𝕜}
    {I J Z T : Set 𝕜} {r : RegularSystem g I J} {d : Distortion.Data g Z}
    {C : ℝ}

theorem prices (r : RegularSystem g I J) (d : Distortion.Data g Z)
    (compact : IsCompact T) (conn : IsPreconnected T)
    (sub : Z ⊆ T) (inside : T ⊆ I) (hx : x ∈ Z) :
    ∃ C : ℝ, Constants d C ∧ ∀ F : 𝕜 → 𝕜, Controlled J F → Estimates Z x F C := by
  obtain ⟨M,big,uniform⟩ :=
    bounded compact conn (sub hx) (inside.trans r.inside) r.compact
  let C := max (max (outerCost d) (wholeCost d)) (max M (max (d.maximum*wholeCost d) d.loss))
  have a : max (outerCost d) (wholeCost d) ≤ C := le_max_left _ _
  have b : max M (max (d.maximum*wholeCost d) d.loss) ≤ C := le_max_right _ _
  have m : M ≤ C := (le_max_left _ _).trans b
  have c : max (d.maximum*wholeCost d) d.loss ≤ C := (le_max_right _ _).trans b
  exact ⟨C,⟨big.trans m,(le_max_left _ _).trans a,(le_max_right _ _).trans a,
    (le_max_left _ _).trans c,(le_max_right _ _).trans c⟩,
    fun F u => (uniform F u).mono sub m⟩

theorem two_sites (d : Distortion.Data g Z) (hx : x ∈ Z)
    (moves : ¬ ∃ z ∈ Z, ∀ a, g a z = z) : ∃ y ∈ Z, y ≠ x := by
  by_contra! eq
  exact moves ⟨x,hx,fun a => eq (g a x) (d.forward a hx)⟩

theorem layer_price {d₁ : ℝ} [Fintype A] (q : ℕ)
    (e : Exponents d₁ q) (W : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (q:ℝ)*t ≤ e.τ ∧
      ∃ U : ℕ, W ≤ U ∧ 0 < U ∧ ∀ N : ℕ, Geometric.width A*N ≤ t*((U*N:ℕ):ℝ) := by
  have pos := e.slope
  let t := min 1 (e.τ / (q+1))
  have p : 0 < t := by unfold t; positivity
  have bound : t*(q+1) ≤ e.τ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨m,big⟩ := exists_nat_gt (Geometric.width A / t)
  let U := W+m+1
  have a : Geometric.width A ≤ t*U := by
    rw [mul_comm]
    exact (div_le_iff₀ p).mp (big.le.trans (Nat.cast_le.mpr (by unfold U; omega)))
  refine ⟨t,p,min_le_left _ _,by linarith only [bound,p],U,by unfold U; omega,
    by unfold U; omega,?_⟩
  intro N
  rw [Nat.cast_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)

theorem mesh_eventually {a ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a*period n ≤ ε := by
  have q : Tendsto (fun n : ℕ => a*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul a
  simpa only [period,tolerance_nat] using q.eventually (ge_mem_nhds pos)

end CutOverlaps.TestGeometry
