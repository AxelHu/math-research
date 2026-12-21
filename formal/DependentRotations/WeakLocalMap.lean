import DependentRotations.WeakMetricStep

/-!
# Moving an exact double commutator from an arbitrary nearby base point
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Op" => E →L[ℝ] E

variable {K : Type*} [Group K] {ρ : K →* (E ≃ₗᵢ[ℝ] E)} {H : Subgroup K}
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace H] [FiniteDimensional ℝ E]

local notation "d" => rotationDist ρ

/-- Every nearby pair of first entries has a local lifting bound
at all sufficiently small scales and at every nearby base point. -/
theorem regular_pair {A B : Op} (hc : ∀ y, Continuous fun g : K => ρ g y)
    (hi : Set.InjOn ρ (H : Set K))
    (hf : FixedPair (bracketPlane ρ H) A B) (ht : tangentUnits ρ H ⊆ bracketPlane ρ H) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (s : ℝ) (a b : H), 0 < s → s ≤ η →
      ‖s⁻¹ • displacement ρ a.val - A‖ ≤ η →
      ‖s⁻¹ • displacement ρ b.val - B‖ ≤ η →
      LiftsAt d a b s C η := by
  obtain ⟨l, hl, h⟩ := barrier_radius hf ht
  let η := min (l / 2) (l ^ 2 / 2)
  have h₁ : η ≤ l / 2 := min_le_left _ _
  have h₂ : η ≤ l ^ 2 / 2 := min_le_right _ _
  have h₃ : η ≤ l := h₁.trans (by linarith)
  refine ⟨l⁻¹, η, inv_pos.mpr hl, by unfold η; positivity, ?_⟩
  intro s a b hs hs' ha hb p x hbase hx
  have hd := rotation_bracket_distance ρ
  have ho := continuous_rotationOp ρ (stdOrthonormalBasis ℝ E) (θ := id) hc
  have hdc (y : K) : Continuous fun t => d t y := (ho.sub continuous_const).norm
  obtain ⟨u, v, he, hm⟩ := minimize_at hd hdc a b p.1 p.2 x (mul_pos hl hs).le
  obtain ⟨hr, hy, hy'⟩ := price_bound_at (hd.nonneg _ _) hl hs
    (add_nonneg (hd.nonneg _ _) (hd.nonneg _ _)) h₂ h₃ he hx
  have hcost : freeDist d (u, v) 1 ≤ l := by
    apply (free_triangle hd (u, v) p 1).trans
    have hfirst : freeDist d (u, v) p ≤ l / 2 := hy
    linarith
  have hz := h s a b u v x hs (hs'.trans h₃) (ha.trans h₃) (hb.trans h₃) hcost hr hm
  refine ⟨(u, v), ?_, hy'⟩
  rw [rotationDist, norm_eq_zero, sub_eq_zero] at hz
  apply Subtype.ext
  exact hi (moves a b u v).property x.property
    (LinearIsometryEquiv.ext fun y => DFunLike.congr_fun hz y)

end DependentRotations.Mixing.Two
