import ObservedBands.ShiftEnergy.Cost

/-! A fixed net of the compact set can be used simultaneously for
all frequencies and all normalized weights. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Finset Metric

variable {V Ω ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω] [Fintype ι]
  {ν : Measure V} [IsFiniteMeasure ν] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : Set V} {L : Ω → V} {D Q : ℝ} {f : V → ℂ}

def Net (E : Set V) (T : Finset V) (r : ℝ) : Prop :=
  ∀ x∈E, ∃ y∈T, y∈E ∧ ‖x-y‖≤r

omit [MeasurableSpace V] [BorelSpace V] [InnerProductSpace ℝ V] in
theorem choose_net (hc : IsCompact E) (d : ℕ) (Q : ℝ) :
    ∃ (r : ℝ) (T : Finset V), 0<r ∧ Net E T r ∧
      2*(2*π*Q*r)^2*(d:ℝ)^2 < 1/2 := by
  classical
  have h : Continuous (fun t : ℝ => 2*(2*π*Q*t)^2*(d:ℝ)^2) := by fun_prop
  have he := ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).eventually_lt_const
    (by norm_num : 2*(2*π*Q*0)^2*(d:ℝ)^2 < 1/2)
  obtain ⟨r,hr,hb⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x from self_mem_nhdsWithin).and he).exists
  obtain ⟨T,ht,hf,hT⟩ := finite_approx_of_totallyBounded hc.totallyBounded r hr
  refine ⟨r,hf.toFinset,hr,?_,hb⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hT hx)
  exact ⟨y,hf.mem_toFinset.mpr hy,ht hy,by rw [←dist_eq_norm]; exact (mem_ball.mp hxy).le⟩

theorem moment_cost (b : OrthonormalBasis ι ℝ V) (hf : Good ν f)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hL : Measurable L)
    (hc : IsCompact E) (he : E.Nonempty) (μ : Measure Ω) [IsFiniteMeasure μ] :
    SquareBound μ (fun t => ∑ i, height ν E (moment Q (b i) f) (L t))
      ((Fintype.card ι:ℝ)^2*maxCost ν μ E L) := by
  have hh (i : ι) := hf.normalized hq hs (b.norm_eq_one i)
  rw [←Finset.card_univ]
  exact square_family (g:=fun i t => height ν E (moment Q (b i) f) (L t)) univ
    (fun i => (height_continuous (hh i) hc).measurable.comp hL)
    (fun i => height_cost μ hL (hh i) hc he)

theorem sampled_cost (hf : Good ν f) (hL : Measurable L)
    (hD : FixedEstimate ν μ L D) (T : Finset V) :
    SquareBound μ (fun t => ∑ y∈T, ‖transform ν f (L t+y)‖) ((T.card:ℝ)^2*D) := by
  exact square_family (g:=fun y t => ‖transform ν f (L t+y)‖) T
    (fun y => (hf.continuous.measurable.comp
      ((show Continuous (fun z : V => z+y) by fun_prop).measurable.comp hL)).norm)
    (fixed_shift hL hf hD)

theorem net_error (b : OrthonormalBasis ι ℝ V) (hf : Good ν f)
    (hq : 0<Q) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hL : Measurable L)
    (hc : IsCompact E) (he : E.Nonempty) (hv : Convex ℝ E) (hD : FixedEstimate ν μ L D)
    {T : Finset V} {r : ℝ} (ht : Net E T r) :
    Cost ν μ E L f ≤ 2*((T.card:ℝ)^2*D) +
      2*(2*π*Q*r)^2*((Fintype.card ι:ℝ)^2*maxCost ν μ E L) := by
  have h := sampled_cost hf hL hD T
  have hm := moment_cost b hf hq hs hL hc he μ
  apply (square_pair (f:=fun t => height ν E f (L t)) (c:=2*π*Q*r)
    ((height_continuous hf hc).measurable.comp hL)
    (fun t => height_nonneg hf he (L t)) ?_ h hm).2
  intro t
  refine (grid_bound b hf hq hs hv hc he (L t) ht).trans_eq ?_
  unfold slope
  ring

end ShiftEnergy
