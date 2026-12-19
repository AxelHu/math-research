import ObservedBands.ShiftEnergy.Coordinate

/-! Lipschitz control uniform over all shifts in a convex set. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Finset Visible

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
  [MeasurableSpace V] [BorelSpace V] {Q : ℝ} {ν : Measure V} [IsFiniteMeasure ν]
  {E : Set V} {f : V → ℂ}

theorem slope_nonneg (b : OrthonormalBasis ι ℝ V) (hf : Good ν f)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (he : E.Nonempty) (ξ : V) :
    0≤slope b Q ν E f ξ :=
  mul_nonneg (by positivity)
    (sum_nonneg fun i _ => height_nonneg (hf.normalized hq hs (b.norm_eq_one i)) he ξ)

theorem slope_continuous (b : OrthonormalBasis ι ℝ V) (hf : Good ν f)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hc : IsCompact E) :
    Continuous (slope b Q ν E f) := by
  have hh (i : ι) := height_continuous (hf.normalized hq hs (b.norm_eq_one i)) hc
  unfold slope
  fun_prop

theorem oscillation (b : OrthonormalBasis ι ℝ V) (hf : Good ν f)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (he : Convex ℝ E) (ξ : V)
    {x y : V} (hx : x∈E) (hy : y∈E) :
    ‖transform ν f (ξ+x)-transform ν f (ξ+y)‖ ≤ slope b Q ν E f ξ*‖x-y‖ := by
  let F (t : ℝ) := transform ν f ((ξ+y)+t • (x-y))
  let D (t : ℝ) := transform ν (tangent f (x-y)) ((ξ+y)+t • (x-y))
  have h₀ : F 0=transform ν f (ξ+y) := by simp [F]
  have h₁ : F 1=transform ν f (ξ+x) := by simp [F,add_assoc,add_comm y]
  rw [←h₀,←h₁]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=F) (f':=D)
    (fun t _ => (transform_along hf hs (ξ+y) (x-y) t).hasDerivWithinAt) ?_
  intro t ht
  have hw : y+t • (x-y)∈E := by
    rw [show y+t • (x-y)=(1-t) • y+t • x by rw [sub_smul,one_smul,smul_sub]; abel]
    exact he hy hx (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
  unfold D
  rw [add_assoc]
  exact derivative_bound b hf hq hs _ _ hw

theorem grid_bound (b : OrthonormalBasis ι ℝ V) (hf : Good ν f)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (he : Convex ℝ E)
    (hc : IsCompact E) (hne : E.Nonempty) (ξ : V)
    {T : Finset V} {r : ℝ} (ht : ∀ x∈E, ∃ y∈T, y∈E ∧ ‖x-y‖≤r) :
    height ν E f ξ ≤ (∑ y∈T, ‖transform ν f (ξ+y)‖)+slope b Q ν E f ξ*r := by
  obtain ⟨x,hx,hv⟩ := height_attained hf hc hne ξ
  obtain ⟨y,hy,hye,hd⟩ := ht x hx
  have hw := (oscillation b hf hq hs he ξ hx hye).trans
    (mul_le_mul_of_nonneg_left hd (slope_nonneg b hf hq hs hne ξ))
  have hl := single_le_sum (f:=fun z => ‖transform ν f (ξ+z)‖)
    (fun _ _ => norm_nonneg _) hy
  linarith only [hv,hw,hl,norm_sub_norm_le (transform ν f (ξ+x)) (transform ν f (ξ+y))]

end ShiftEnergy
