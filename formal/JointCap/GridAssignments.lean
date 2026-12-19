import JointCap.GridEntropyBound

/-! Turning the inverse images of the actual projection cells into
disjoint tube assignments. An observation only needs continuity on X. -/

noncomputable section

open Real MeasureTheory
open scoped Classical

namespace JointCap

variable {V Y B : Type*}

theorem histogram_of_finite_image [MeasurableSpace V] {μ : Measure V}
    [IsProbabilityMeasure μ] {X : Set V} {f : V → B} (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hm : ∀ z, MeasurableSet {x | f x = z}) (hf : (f '' X).Finite) :
    FiniteHistogram (cellProbability μ f) := by
  let m := cellProbability μ f
  have hsub : {z | 0 < m z} ⊆ f '' X := by
    intro z hz
    by_contra h
    have he : m z = 0 :=
      cellProbability_zero (hμ.mono fun x hx hx' => h ⟨x, hx, hx'⟩)
    exact (show 0 < m z from hz).ne he.symm
  have hs := hf.subset hsub
  have hmem (z : B) : z ∈ occupiedLabels m ↔ 0 < m z := by
    rw [occupiedLabels, dif_pos hs, Set.Finite.mem_toFinset]
    rfl
  have ht : ∀ᵐ x ∂μ, f x ∈ hf.toFinset :=
    hμ.mono fun x hx => hf.mem_toFinset.mpr ⟨x, hx, rfl⟩
  refine ⟨hs, fun _ => measureReal_nonneg, ?_⟩
  apply Eq.trans _ (cellProbability_total hm ht)
  apply Finset.sum_subset
  · exact fun z hz => hf.mem_toFinset.mpr (hsub ((hmem z).mp hz))
  · intro z _ hz
    exact le_antisymm (not_lt.mp fun h => hz ((hmem z).mpr h)) measureReal_nonneg

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def imageGrid (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (n : ℝ) : Y → Fin (Module.finrank ℝ Y) → ℤ :=
  cubeLabel (cubeSide (Module.finrank ℝ Y)) n 0 ∘ targetChart Y

theorem imageGrid_dist {x y : Y} {n : ℝ} (h : imageGrid Y n x = imageGrid Y n y) :
    dist x y ≤ exp (-n) := by
  have hd := cubeLabel_diameter (cubeSide_pos (Module.finrank ℝ Y))
    (ι := Fin (Module.finrank ℝ Y)) (by rw [Fintype.card_fin]; exact cubeSide_sq _)
    (n := n) (o := 0) (x := targetChart Y x) (y := targetChart Y y) h
  rw [dist_eq_norm, ← map_sub] at hd
  rw [dist_eq_norm]
  exact (targetChart_le _).trans hd

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : V → Y} {X : Set V}

omit [NormedSpace ℝ V] in
theorem imageGrid_finite (hX : IsCompact X) (hne : X.Nonempty) (hF : ContinuousOn F X)
    (n : ℝ) : ((imageGrid Y n ∘ F) '' X).Finite := by
  let g := targetChart Y ∘ F
  have hg : ContinuousOn g X := (targetChart Y).continuous.comp_continuousOn hF
  obtain ⟨x, _, hx⟩ := hX.exists_isMaxOn hne hg.norm
  let D := (2 * ‖g x‖) / exp (-n)
  have hd : ∀ y ∈ g '' X, ∀ z ∈ g '' X, dist y z ≤ D * exp (-n) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [show D * exp (-n) = _ from div_mul_cancel₀ (2 * ‖g x‖) (exp_pos (-n)).ne']
    apply (dist_le_norm_add_norm _ _).trans
    have hy' : ‖g y‖ ≤ ‖g x‖ := hx hy
    have hz' : ‖g z‖ ≤ ‖g x‖ := hx hz
    linarith only [hy', hz']
  have hn := (cubeLabel_count (cubeSide_pos (Module.finrank ℝ Y)) 0 hd).1
  rw [Set.image_image] at hn
  exact hn

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure V} {K : Set (V →L[ℝ] Y)} {P : V →L[ℝ] Y} {δ : ℝ}

omit [NormedSpace ℝ V] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Outside the carrier the observation can be replaced by the constant zero. -/
theorem measurable_representative (hX : MeasurableSet X) (hF : ContinuousOn F X) :
    ∃ G : V → Y, Measurable G ∧ Set.EqOn G F X := by
  refine ⟨X.piecewise F (fun _ => 0), hF.measurable_piecewise continuousOn_const hX, ?_⟩
  exact fun _ hx => Set.piecewise_eq_of_mem _ _ _ hx

omit [NormedSpace ℝ V] in
theorem image_histogram [IsProbabilityMeasure μ] (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hF : ContinuousOn F X) (n : ℝ) :
    FiniteHistogram (cellProbability (μ.map F) (imageGrid Y n)) := by
  obtain ⟨G, hm, he⟩ := measurable_representative hX.isClosed.measurableSet hF
  have hmap : μ.map F = μ.map G := Measure.map_congr (hμ.mono fun _ hx => (he hx).symm)
  have hf (z : Fin (Module.finrank ℝ Y) → ℤ) : MeasurableSet {y | imageGrid Y n y = z} :=
    measurable_cube_fiber (targetChart Y).continuous (cubeSide_pos _) n 0 z
  rw [hmap, cellProbability_map μ hm hf]
  exact histogram_of_finite_image hμ (fun z => (hf z).preimage hm)
    (imageGrid_finite hX hμ.exists (hF.congr he) n)

def gridPiece (X : Set V) (F : V → Y) (n : ℝ) (z : Fin (Module.finrank ℝ Y) → ℤ) :=
  X ∩ {x | imageGrid Y n (F x) = z}

omit [NormedSpace ℝ V] in
theorem gridPiece_measure (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hF : ContinuousOn F X) (n : ℝ) (z : Fin (Module.finrank ℝ Y) → ℤ) :
    MeasurableSet (gridPiece X F n z) ∧
      μ.real (gridPiece X F n z) = cellProbability (μ.map F) (imageGrid Y n) z := by
  obtain ⟨G, hm, he⟩ := measurable_representative hX hF
  have hmap : μ.map F = μ.map G := Measure.map_congr (hμ.mono fun _ hx => (he hx).symm)
  have hf (v : Fin (Module.finrank ℝ Y) → ℤ) : MeasurableSet {y | imageGrid Y n y = v} :=
    measurable_cube_fiber (targetChart Y).continuous (cubeSide_pos _) n 0 v
  have hpiece : gridPiece X F n z = X ∩ G ⁻¹' {y | imageGrid Y n y = z} := by
    ext x
    by_cases hx : x ∈ X
    · simp [gridPiece, hx, he hx]
    · simp [gridPiece, hx]
  rw [hpiece, hmap, cellProbability_map μ hm hf]
  refine ⟨hX.inter ((hf _).preimage hm), ?_⟩
  apply measureReal_congr
  filter_upwards [hμ] with x hx
  exact propext (and_iff_right hx)

theorem grid_assignment (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hP : P ∈ K) (hF : Near X P F δ) (n : ℝ) (z : Fin (Module.finrank ℝ Y) → ℤ) :
    ∃ A : Assignment X K δ, A.part.piece = gridPiece X F n z ∧ A.part.time = n := by
  have hc : ∃ y : Y, gridPiece X F n z ⊆ Tube X F y (exp (-n)) := by
    by_cases hs : (gridPiece X F n z).Nonempty
    · obtain ⟨x, hx⟩ := hs
      refine ⟨F x, fun w hw => ⟨hw.1, ?_⟩⟩
      exact imageGrid_dist (show imageGrid Y n (F w) = imageGrid Y n (F x)
        from Eq.trans hw.2 (Eq.symm hx.2))
    · exact ⟨0, fun x hx => False.elim (hs ⟨x, hx⟩)⟩
  obtain ⟨y, hy⟩ := hc
  exact ⟨⟨P, hP, ⟨_, F, y, n, (gridPiece_measure hX hμ hF.cont n z).1, hF, hy⟩⟩, rfl, rfl⟩

end JointCap
