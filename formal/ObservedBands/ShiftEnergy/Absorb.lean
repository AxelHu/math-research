import ObservedBands.ShiftEnergy.Net

/-! Close the estimate by taking the supremum over unit weights.
The finite measure of the outer frequency space is used only for
finiteness of this supremum, and does not enter the result. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Finset

variable {V Ω ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω] [Fintype ι]
  {ν : Measure V} [IsFiniteMeasure ν] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : Set V} {L : Ω → V} {D Q : ℝ} {f : V → ℂ}

omit [BorelSpace V] in
theorem max_nonnegative (ν : Measure V) [IsFiniteMeasure ν] (μ : Measure Ω)
    [IsFiniteMeasure μ] (he : E.Nonempty) (L : Ω → V) :
    0≤maxCost ν μ E L :=
  le_trans (show 0≤Cost ν μ E L (fun _ => 1) from integral_nonneg fun _ => sq_nonneg _)
    (le_csSup (bounded_cost L he ν μ) ⟨_,constant_good ν,rfl⟩)

theorem absorb (b : OrthonormalBasis ι ℝ V) (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q)
    (hL : Measurable L) (hc : IsCompact E) (he : E.Nonempty) (hv : Convex ℝ E)
    (hD : FixedEstimate ν μ L D) {T : Finset V} {r : ℝ} (ht : Net E T r)
    (hr : 2*(2*π*Q*r)^2*(Fintype.card ι:ℝ)^2 < 1/2) :
    maxCost ν μ E L ≤ 4*(T.card:ℝ)^2*D := by
  have hu : maxCost ν μ E L ≤ 2*((T.card:ℝ)^2*D) +
      2*(2*π*Q*r)^2*((Fintype.card ι:ℝ)^2*maxCost ν μ E L) := by
    unfold maxCost
    refine csSup_le ⟨_,_,constant_good ν,rfl⟩ ?_
    rintro _ ⟨g,hg,rfl⟩
    exact net_error b hg hq hs hL hc he hv hD ht
  linarith only [hu,mul_le_mul_of_nonneg_right hr.le (max_nonnegative ν μ he L)]

def envelope (b : OrthonormalBasis ι ℝ V) (Q : ℝ) (ν : Measure V) (E : Set V)
    (f : V → ℂ) (ξ : V) := height ν E f ξ+slope b Q ν E f ξ

theorem envelope_continuous (b : OrthonormalBasis ι ℝ V)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hc : IsCompact E) (hf : Good ν f) :
    Continuous (envelope b Q ν E f) :=
  (height_continuous hf hc).add (slope_continuous b hf hq hs hc)

theorem amplitude (b : OrthonormalBasis ι ℝ V)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (he : E.Nonempty) (hv : Convex ℝ E)
    (hf : Good ν f) (ξ : V) :
    Amplitude E (fun v => transform ν f (ξ+v)) (envelope b Q ν E f ξ) := by
  have hl := height_nonneg hf he ξ
  have hu := slope_nonneg b hf hq hs he ξ
  refine ⟨add_nonneg hl hu,fun _ hx => (le_height hf ξ hx).trans
    (le_add_of_nonneg_right hu),?_⟩
  exact fun x hx y hy => (oscillation b hf hq hs hv ξ hx hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hl) (norm_nonneg _))

theorem envelope_cost (b : OrthonormalBasis ι ℝ V)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hc : IsCompact E) (he : E.Nonempty)
    (hL : Measurable L) (hf : Good ν f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    SquareBound μ (fun t => envelope b Q ν E f (L t))
      ((2 + 2*(2*π*Q)^2*(Fintype.card ι:ℝ)^2)*maxCost ν μ E L) := by
  have hh := height_cost μ hL hf hc he
  have hm := moment_cost b hf hq hs hL hc he μ
  rw [add_mul,mul_assoc (2*(2*π*Q)^2)]
  exact square_pair ((envelope_continuous b hq hs hc hf).measurable.comp hL)
    (fun t => add_nonneg (height_nonneg hf he _) (slope_nonneg b hf hq hs he _))
    (fun _ => le_rfl) hh hm

end ShiftEnergy
