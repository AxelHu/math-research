import JointCap.GridSection

/-! A change of linear coordinates for an arbitrary finite-dimensional real
normed target. The original adjacency radius stays in the target norm. -/

noncomputable section

open Real MeasureTheory

namespace JointCap

variable {V Y : Type*} {ι : Type} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R n M c : ℝ} {Q : V →L[ℝ] Y} {a : Family V}

/-- Rescale an arbitrary coordinate chart so that Euclidean distances
dominate distances in the given norm. -/
def expandingChart (e : Y ≃L[ℝ] EuclideanSpace ℝ ι) : Y →L[ℝ] EuclideanSpace ℝ ι :=
  max 1 ‖e.symm.toContinuousLinearMap‖ • e.toContinuousLinearMap

theorem expandingChart_le (e : Y ≃L[ℝ] EuclideanSpace ℝ ι) (y : Y) :
    ‖y‖ ≤ ‖expandingChart e y‖ := by
  have h := e.symm.toContinuousLinearMap.le_opNorm (e y)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
  have hpos : (0 : ℝ) ≤ max 1 ‖e.symm.toContinuousLinearMap‖ :=
    zero_le_one.trans (le_max_left _ _)
  rw [expandingChart, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hpos, ContinuousLinearEquiv.coe_coe]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

def targetChart (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] :
    Y →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)) :=
  expandingChart (ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm)

theorem targetChart_le [FiniteDimensional ℝ Y] (y : Y) :
    ‖y‖ ≤ ‖targetChart Y y‖ :=
  expandingChart_le _ y

def chartBudget (L : Y →L[ℝ] EuclideanSpace ℝ ι) (c R M : ℝ) : ℝ :=
  cubeCount (Fintype.card ι) c (‖L‖ * (2 + 2 * R + 2 * R * M))

theorem chart_grid_geometry (a : Family V) {L : Y →L[ℝ] EuclideanSpace ℝ ι}
    (hL : ∀ y, ‖y‖ ≤ ‖L y‖) (hc : 0 < c) (hd : (Fintype.card ι : ℝ) * c^2 ≤ 1)
    (hR : 0 ≤ R) (hM : ‖Q‖ ≤ M) (n : ℝ) (o : ι → ℝ) :
    0 < chartBudget L c R M ∧
    GridBound a Q R n (centerCube a Q L c n o) (chartBudget L c R M) ∧
    GridClique a Q R n (centerCube a Q L c n o) := by
  refine ⟨Nat.cast_pos.mpr (cubeCount_pos _ _ _), ?_, ?_⟩
  · intro s hs
    let g := fun i => L (Q (a.b i))
    let D := ‖L‖ * (2 + 2 * R + 2 * R * M)
    have hdiam : ∀ x ∈ g '' (s : Set a.I), ∀ y ∈ g '' (s : Set a.I),
        dist x y ≤ D * exp (-n) := by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      have hdist : dist (Q (a.b i)) (Q (a.b j)) ≤ (2 + 2 * R + 2 * R * M) * exp (-n) := by
        apply (hs i hi j hj).trans
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact add_le_add_right (mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num) hR)) _
      unfold g D
      rw [dist_eq_norm, ← map_sub, mul_assoc ‖L‖]
      rw [dist_eq_norm] at hdist
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
    have hcount := (cubeLabel_count hc o hdiam).2
    rw [Set.image_image] at hcount
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset, gridCells_coe]
    exact hcount
  · intro i j hij
    have he := cubeLabel_diameter hc hd hij
    rw [dist_eq_norm, ← map_sub] at he
    unfold Adj
    rw [dist_eq_norm]
    apply ((hL _).trans he).trans
    apply le_mul_of_one_le_left (exp_pos _).le
    have hnonneg := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hR) (norm_nonneg Q)
    linarith only [hnonneg, hR]

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}

theorem Family.Valid.postcompose (ha : a.Valid μ K) (L : Y →L[ℝ] EuclideanSpace ℝ ι) :
    a.Valid μ ((fun P => L.comp P) '' K) := by
  refine ⟨ha.nonneg, ha.total, ha.contract, ?_, ha.law⟩
  rintro i _ ⟨P, hP, rfl⟩
  exact ⟨P.comp (a.U i), ha.stable i P hP, rfl⟩

variable [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ]

theorem chart_grid_gap (ha : a.Valid μ K) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (ht : ∀ i, n ≤ a.duration i) (hM : ‖Q‖ ≤ M)
    (L : Y →L[ℝ] EuclideanSpace ℝ ι) (hc : 0 < c) (o : ι → ℝ) :
    EntropyGap (cellProbability (μ.map Q) (cubeLabel c n o ∘ L))
      (gridMass a (centerCube a Q L c n o))
      (log (cubeNeighborCount (Fintype.card ι) c (‖L‖ * M * R))) := by
  have hb := (L.opNorm_comp_le Q).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg L))
  have hi : Isometry (fun x : EuclideanSpace ℝ ι => x) := fun _ _ => rfl
  rw [cellProbability_map (f := cubeLabel c n o ∘ L) μ Q.continuous.measurable
    (measurable_cube_fiber L.continuous hc n o)]
  exact centerCube_gap (ha.postcompose L) hx ht hb hi hc o

end JointCap
