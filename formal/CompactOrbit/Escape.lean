import CompactOrbit.WordLaws

/-!
# A uniform missing cylinder for affine hyperplanes

A single depth works for all hyperplanes. Compactness is invoked on the dual
unit sphere, so no exact separation or arithmetic assumptions are used.
-/

noncomputable section
open Filter Topology

namespace CompactOrbit.Blocks

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : Blocks I E}

structure Geometry (b : Blocks I E) : Prop where
  compact : IsCompact b.carrier
  full : vectorSpan ℝ b.carrier = ⊤
  contracts : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i x y,
    dist (b.step i x) (b.step i y) ≤ r * dist x y

theorem Geometry.separates (h : Geometry b) (L : E →L[ℝ] ℝ) (hl : L ≠ 0) :
    ∃ x y : b.carrier, L x ≠ L y := by
  by_contra! he
  have hker : vectorSpan ℝ b.carrier ≤ L.toLinearMap.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    change L (x - y) = 0
    rw [map_sub, sub_eq_zero]
    exact he ⟨x, hx⟩ ⟨y, hy⟩
  rw [h.full] at hker
  exact hl (ContinuousLinearMap.ext fun x => hker (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ E)))

theorem word_contraction {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ i x y, dist (b.step i x) (b.step i y) ≤ r * dist x y)
    (n : ℕ) (u : LetterWord I n) (x y : E) :
    dist (b.word n u x) (b.word n u y) ≤ r^n * dist x y := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (hc (u 0) _ _).trans (mul_le_mul_of_nonneg_left (ih (Fin.tail u)) hr)

variable [FiniteDimensional ℝ E]

theorem Geometry.width (h : Geometry b) {r C : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hC : 0 ≤ C) :
    ∃ m : ℕ, 0 < m ∧ ∀ L : E →L[ℝ] ℝ, ‖L‖ = 1 →
      ∃ x y : b.carrier, 2 * (r ^ m * C) < |L x - L y| := by
  let U (n : ℕ) : Set (E →L[ℝ] ℝ) :=
    ⋃ x : b.carrier, ⋃ y : b.carrier, {L | 2 * (r ^ n * C) < |L x - L y|}
  have hopen (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iUnion
    intro x
    apply isOpen_iUnion
    intro y
    exact isOpen_lt continuous_const
      (((continuous_id.clm_apply continuous_const).sub
        (continuous_id.clm_apply continuous_const)).abs)
  have hcover : Metric.sphere (0 : E →L[ℝ] ℝ) 1 ⊆ ⋃ n, U n := by
    intro L hl
    rw [Metric.mem_sphere, dist_zero_right] at hl
    obtain ⟨x, y, hxy⟩ := h.separates L (norm_ne_zero_iff.mp (by rw [hl]; norm_num))
    have ht : Tendsto (fun n : ℕ => 2 * (r ^ n * C)) atTop (𝓝 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const C).const_mul 2)
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hxy)))).exists
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, hn⟩⟩⟩
  obtain ⟨s, hs⟩ := (isCompact_sphere _ _).elim_finite_subcover U hopen hcover
  refine ⟨s.sup id + 1, Nat.succ_pos _, ?_⟩
  intro L hl
  have hm := hs (show L ∈ Metric.sphere (0 : E →L[ℝ] ℝ) 1 by
    rwa [Metric.mem_sphere, dist_zero_right])
  simp only [U, Set.mem_iUnion, Set.mem_setOf_eq] at hm
  obtain ⟨n, hn, x, y, he⟩ := hm
  have hn' : n ≤ s.sup id + 1 := (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
  exact ⟨x, y, lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr'.le hn') hC) (by norm_num)) he⟩

def Missing (b : Blocks I E) (m : ℕ) : Prop :=
  ∀ L : E →L[ℝ] ℝ, L ≠ 0 → ∀ t : ℝ, ∃ u, ∀ x ∈ b.carrier, L (b.word m u x) ≠ t

theorem Geometry.missing (h : Geometry b) : ∃ m : ℕ, 0 < m ∧ Missing b m := by
  obtain ⟨r, hr, hr', hc⟩ := h.contracts
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h.compact.isBounded
  obtain ⟨m, hm, hw⟩ := h.width hr hr' (dist_nonneg.trans (hC b.mem b.mem))
  refine ⟨m, hm, ?_⟩
  intro L hl t
  by_contra! hhit
  let D : E →L[ℝ] ℝ := ‖L‖⁻¹ • L
  have hd : ‖D‖ = 1 := by
    rw [show D = ‖L‖⁻¹ • L from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr hl)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hl)]
  have hband (x : b.carrier) : |D x - ‖L‖⁻¹ * t| ≤ r ^ m * C := by
    obtain ⟨u, y, hy, hyx⟩ := b.word_covers m _ x.property
    obtain ⟨z, hz, he⟩ := hhit u
    have hdv : D (b.word m u z) = ‖L‖⁻¹ * t := by
      simp [D, he]
    rw [← hdv, ← hyx, ← map_sub, ← Real.norm_eq_abs]
    apply (D.le_opNorm _).trans
    rw [hd, one_mul, ← dist_eq_norm]
    exact (word_contraction hr hc m u y z).trans
      (mul_le_mul_of_nonneg_left (hC hy hz) (pow_nonneg hr _))
  obtain ⟨x, y, hlt⟩ := hw D hd
  have hx := abs_le.mp (hband x)
  have hy := abs_le.mp (hband y)
  exact hlt.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

end CompactOrbit.Blocks
