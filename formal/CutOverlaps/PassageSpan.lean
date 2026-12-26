import CutOverlaps.JunctionFibres
import CutOverlaps.PassageSkewProduct

/-! Equality of the tube readings almost everywhere for countably many radii detects a closed set exactly. Consequently the closed fibres are deterministic. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

def Reads (U : ℕ → ℕ → Set E) (S : Set E) :=
  ∀ j n, ∀ᵐ v ∂ballLaw E n, (∃ w ∈ S, dist v w < Bridge.scale j) ↔ v ∈ U j n

theorem compare {U : ℕ → ℕ → Set E} {S T : Set E}
    (s : Reads U S) (t : Reads U T) (c : IsClosed T) : S ⊆ T := by
  intro x hx
  rw [← c.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have lim : Tendsto Bridge.scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨j,hj⟩ := (lim.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  let O := Metric.ball x (Bridge.scale j)
  have big : 0 < ballLaw E n O := by
    rw [ballLaw,Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    have o : O ∈ 𝓝 x := Metric.ball_mem_nhds x (Bridge.scale_pos j)
    have m : x ∈ Metric.ball (0:E) n := by simpa [Metric.mem_ball] using hn
    exact volume.measure_pos_of_mem_nhds (inter_mem o (Metric.isOpen_ball.mem_nhds m))
  obtain ⟨v,⟨a,b⟩,hv⟩ : ∃ v, (((∃ w ∈ S, dist v w < Bridge.scale j) ↔ v ∈ U j n) ∧
      ((∃ w ∈ T, dist v w < Bridge.scale j) ↔ v ∈ U j n)) ∧ v ∈ O := by
    by_contra q
    exact big.ne' (measure_mono_null (fun v hv p => q ⟨v,p,hv⟩)
      (ae_iff.mp ((s j n).and (t j n))))
  obtain ⟨w,hw,lt⟩ := b.mpr (a.mp ⟨x,hx,hv⟩)
  refine ⟨w,hw,(dist_triangle x v w).trans_lt ?_⟩
  rw [dist_comm x v]
  have l : dist v x < Bridge.scale j := hv
  linarith

variable [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure μ]

theorem deterministic (R : A → E ≃ₗᵢ[ℝ] E)
    (mp : MeasurePreserving (shift 1) μ μ) (tr : CommonStates.Readout.Trivial (halves μ))
    (h : Hits D) (c : ∀ x, IsClosed (D x))
    (le : ∀ᵐ x ∂μ, ∀ w ∈ D (shift 1 x), R (x 0) w ∈ D x) :
    ∃ y : Path A, ∀ᵐ x ∂μ, D x = D y := by
  choose U u using fun j n => tube_fibre R mp tr h le (Bridge.scale j) n
  have a : ∀ᵐ x ∂μ, Reads U (D x) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun n => u j n
  obtain ⟨y,hy⟩ := a.exists
  exact ⟨y,a.mono fun x hx => (compare hx hy (c y)).antisymm (compare hy hx (c x))⟩

end CutOverlaps.History.Junction.Span
end

/-! The actual conditional point support is open-hit measurable and contains the sampled point almost surely. These facts use only disintegration. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

open TopologicalSpace
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A] [IsProbabilityMeasure μ]
    {Y : Path A → E} {f : A → E ≃ᵃ[ℝ] E} {ρ : A → ℝ}

def cloud (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (Y : Path A → E) (z : Stream A) : Set E :=
  ((Slice.posterior μ past z).map Y).support

theorem cloud_hits (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (mY : Measurable Y) : Hits (cloud μ Y) := by
  intro O o
  have h : {z | ∃ x ∈ cloud μ Y z, x ∈ O} =
      {z | 0 < Slice.posterior μ past z (Y ⁻¹' O)} := by
    ext z
    simp only [mem_setOf_eq,cloud,←Measure.map_apply mY o.measurableSet]
    constructor
    · rintro ⟨x,hx,xo⟩
      exact (Measure.mem_support_iff_forall x).mp hx O (o.mem_nhds xo)
    intro q
    obtain ⟨x,ho,hx⟩ := Measure.nonempty_inter_support_of_pos q
    exact ⟨x,hx,ho⟩
  rw [h]
  exact measurableSet_lt measurable_const
    (ProbabilityTheory.Kernel.measurable_coe _ (mY o.measurableSet))

theorem sampled (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (mY : Measurable Y) : ∀ᵐ x ∂μ, Y x ∈ cloud μ Y (past x) := by
  haveI := (countable_countableBasis E).to_subtype
  have a := ae_all_iff.mpr fun O : countableBasis E =>
    Slice.charges_self (μ:=μ) past_m (mY (isOpen_of_mem_countableBasis O.property).measurableSet)
  filter_upwards [a] with x hx
  refine (isBasis_countableBasis E).nhds_hasBasis.mem_measureSupport.mpr ?_
  rintro O ⟨o,b⟩
  rw [Measure.map_apply mY (isOpen_of_mem_countableBasis o).measurableSet]
  exact ENNReal.toReal_pos_iff.mp (hx ⟨O,o⟩ b) |>.1

theorem cloud_le (μ : Measure (Path A)) [IsProbabilityMeasure μ] (mY : Measurable Y) :
    ∀ᵐ z ∂μ.map past, cloud μ Y z ⊆ (μ.map Y).support := by
  have a : ∀ᵐ x ∂μ, Y x ∈ (μ.map Y).support :=
    ae_of_ae_map mY.aemeasurable Measure.support_mem_ae
  filter_upwards [Slice.conditional_ae past_m a] with z hz
  exact Measure.support_subset_of_isClosed Measure.isClosed_support
    ((ae_map_iff mY.aemeasurable Measure.isClosed_support.measurableSet).mpr hz)

end CutOverlaps.History.Junction.Span
end

/-! Disintegrate the previous typical point over the present past. That past already determines the previous letter and the previous past. The resulting closed support inclusion requires no equivalence of conditional measures. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

open TopologicalSpace
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A] [IsProbabilityMeasure μ]
    {Y : Path A → E} {f : A → E ≃ᵃ[ℝ] E} {ρ : A → ℝ}

theorem support_step (mp : MeasurePreserving (shift 1) μ μ)
    (mY : Measurable Y) (code : ∀ᵐ x ∂μ, Y x = f (x 0) (Y (shift 1 x))) :
    ∀ᵐ x ∂μ, f (x 0) '' cloud μ Y (past (shift 1 x)) ⊆ cloud μ Y (past x) := by
  have b : MeasurePreserving (shift (-1)) μ μ := by
    simpa only [Nat.cast_one] using (stationary_shifts mp 1).2
  have e : ∀ᵐ y ∂μ, f (y (-1)) (Y y) ∈ cloud μ Y (past (shift (-1) y)) := by
    filter_upwards [b.quasiMeasurePreserving.ae ((sampled μ mY).and code)] with y hy
    have a := hy.1
    rw [hy.2,add_at] at a
    simpa [shift] using a
  letI := upgradeStandardBorel (Stream A)
  have h := (Slice.realized (μ:=μ) past_m).and (Slice.conditional_ae past_m e)
  filter_upwards [mp.quasiMeasurePreserving.ae (ae_of_ae_map past_m.aemeasurable h)] with x hx
  have c : IsClosed ((f (x 0)) ⁻¹' cloud μ Y (past x)) :=
    Measure.isClosed_support.preimage (f (x 0)).continuous_of_finiteDimensional
  apply image_subset_iff.mpr
  apply Measure.support_subset_of_isClosed c
  apply (ae_map_iff mY.aemeasurable c.measurableSet).mpr
  filter_upwards [hx.1,hx.2] with y hy ey
  have a : y (-1) = x 0 := by simpa [shift] using same_before hy (j:= -1) (by omega)
  have d : past (shift (-1) y) = past x := by
    simpa [add_at] using Trip.past_shift hy (-1) (by omega)
  rw [a,d] at ey
  exact ey

def hull (μ : Measure (Path A)) [IsProbabilityMeasure μ] (Y : Path A → E) (x : Path A) :=
  affineSpan ℝ (cloud μ Y (past x))

theorem hull_step (mp : MeasurePreserving (shift 1) μ μ)
    (mY : Measurable Y) (code : ∀ᵐ x ∂μ, Y x = f (x 0) (Y (shift 1 x))) :
    ∀ᵐ x ∂μ, (hull μ Y (shift 1 x)).map (f (x 0)).toAffineMap ≤ hull μ Y x := by
  filter_upwards [support_step mp mY code] with x hx
  rw [hull,AffineSubspace.map_span]
  exact affineSpan_mono _ hx

end CutOverlaps.History.Junction.Span
end

/-! The orthogonal factors transport posterior directions into one another. Testing all open tubes against invariant ball volumes makes the direction deterministic even before any dimension comparison. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

open TopologicalSpace
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A] [IsProbabilityMeasure μ]
    {Y : Path A → E} {f : A → E ≃ᵃ[ℝ] E} {ρ : A → ℝ}

def orth (e : E ≃ᵃ[ℝ] E) {r : ℝ} (hr : 0 < r)
    (sim : ∀ x y, dist (e x) (e y) = r * dist x y) : E ≃ₗᵢ[ℝ] E :=
  let L : E →ₗᵢ[ℝ] E := {
    toLinearMap := r⁻¹ • e.linear.toLinearMap
    norm_map' x := by
      change ‖r⁻¹ • e.linear x‖ = ‖x‖
      have q : e.linear (x-0) = e x - e 0 := e.toAffineMap.linearMap_vsub _ _
      rw [sub_zero] at q
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,q,←dist_eq_norm,
        sim,dist_zero_right,inv_mul_cancel_left₀ hr.ne']
  }
  L.toLinearIsometryEquiv rfl

theorem direction_const (mp : MeasurePreserving (shift 1) μ μ)
    (tr : CommonStates.Readout.Trivial (halves μ))
    (pos : ∀ a, 0 < ρ a) (sim : ∀ a x y, dist (f a x) (f a y) = ρ a * dist x y)
    (mY : Measurable Y) (code : ∀ᵐ x ∂μ, Y x = f (x 0) (Y (shift 1 x))) :
    ∃ V : Submodule ℝ E, ∀ᵐ x ∂μ, (hull μ Y x).direction = V := by
  let R := fun a => orth (f a) (pos a) (sim a)
  let D := fun x => ((hull μ Y x).direction : Set E)
  have hi : Hits D := ((cloud_hits μ mY).precomp past_m).planes
  have cl (x) : IsClosed (D x) := (hull μ Y x).direction.closed_of_finiteDimensional
  have le : ∀ᵐ x ∂μ, ∀ w ∈ D (shift 1 x), R (x 0) w ∈ D x := by
    filter_upwards [hull_step mp mY code] with x ix
    have a := AffineSubspace.direction_le ix
    rw [AffineSubspace.map_direction] at a
    intro w hw
    have c : (f (x 0)).linear w ∈ (hull μ Y x).direction :=
      a (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
    exact (hull μ Y x).direction.smul_mem (ρ (x 0))⁻¹ c
  obtain ⟨y,h⟩ := deterministic R mp tr hi cl le
  exact ⟨_,h.mono fun x hx => SetLike.coe_injective hx⟩

end CutOverlaps.History.Junction.Span
end

/-! The offset of the posterior hull is a common observable. Open hits represent it in the past, and the actual coded point represents it in the future. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

open TopologicalSpace
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A] [IsProbabilityMeasure μ]
    {Y : Path A → E} {f : A → E ≃ᵃ[ℝ] E} {ρ : A → ℝ}

open Similarities

variable {V : Submodule ℝ E}

theorem offset_open (tr : CommonStates.Readout.Trivial (halves μ)) (mY : Measurable Y)
    (read : ∃ g : Stream A → E, Measurable g ∧ Y =ᵐ[μ] g ∘ future)
    (d : ∀ᵐ x ∂μ, (hull μ Y x).direction = V)
    (O : Set E) (o : IsOpen O) :
    ∀ᵐ x ∂μ, proj V (Y x) ∈ O ↔ 0 < μ {x | proj V (Y x) ∈ O} := by
  have s := o.preimage (proj V).continuous
  refine common_const (S:={x | proj V (Y x) ∈ O}) tr ?_ ?_
  · refine ⟨_,cloud_hits μ mY _ s,eventuallyEq_set.mpr ?_⟩
    filter_upwards [sampled μ mY,d] with x hx dx
    refine ⟨fun h => ⟨Y x,hx,h⟩,?_⟩
    rintro ⟨y,hy,oy⟩
    have p : proj V (Y x) = proj V y := by
      apply projection_eq.mpr
      rw [←dx]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ hx)
        (subset_affineSpan _ _ hy)
    exact show proj V (Y x) ∈ O from p.symm ▸ (show proj V y ∈ O from oy)
  obtain ⟨g,m,e⟩ := read
  refine ⟨_,m s.measurableSet,eventuallyEq_set.mpr ?_⟩
  filter_upwards [e] with x hx
  exact iff_of_eq (congrArg (fun v => proj V v ∈ O) hx)

theorem offset (tr : CommonStates.Readout.Trivial (halves μ)) (mY : Measurable Y)
    (read : ∃ g : Stream A → E, Measurable g ∧ Y =ᵐ[μ] g ∘ future)
    (d : ∀ᵐ x ∂μ, (hull μ Y x).direction = V) :
    ∃ u : E, ∀ᵐ x ∂μ, proj V (Y x) = u := by
  haveI := (countable_countableBasis E).to_subtype
  have a := ae_all_iff.mpr fun O : countableBasis E =>
    offset_open tr mY read d O.val (isOpen_of_mem_countableBasis O.property)
  obtain ⟨y,hy⟩ := a.exists
  refine ⟨proj V (Y y),?_⟩
  filter_upwards [a] with x hx
  by_contra e
  have m : proj V (Y x) ∈ ({proj V (Y y)} : Set E)ᶜ := e
  obtain ⟨O,o,p,q⟩ := (isBasis_countableBasis E).exists_subset_of_mem_open
    m isClosed_singleton.isOpen_compl
  exact q ((hy ⟨O,o⟩).mpr ((hx ⟨O,o⟩).mp p)) rfl

end CutOverlaps.History.Junction.Span
end

/-! The common offset identifies the conditional hull with the marginal hull. Disintegration gives the assertion also for almost every value of the past, without presupposing a measurable equality predicate for affine subspaces. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

open TopologicalSpace
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A] [IsProbabilityMeasure μ]
    {Y : Path A → E} {f : A → E ≃ᵃ[ℝ] E} {ρ : A → ℝ}

open Similarities

theorem same (mp : MeasurePreserving (shift 1) μ μ)
    (tr : CommonStates.Readout.Trivial (halves μ))
    (pos : ∀ a, 0 < ρ a) (sim : ∀ a x y, dist (f a x) (f a y) = ρ a * dist x y)
    (mY : Measurable Y) (code : ∀ᵐ x ∂μ, Y x = f (x 0) (Y (shift 1 x)))
    (read : ∃ g : Stream A → E, Measurable g ∧ Y =ᵐ[μ] g ∘ future) :
    ∀ᵐ x ∂μ, hull μ Y x = affineSpan ℝ (μ.map Y).support := by
  obtain ⟨V,d⟩ := direction_const mp tr pos sim mY code
  obtain ⟨u,a⟩ := offset tr mY read d
  filter_upwards [sampled μ mY,ae_of_ae_map past_m.aemeasurable (cloud_le μ mY),d,a]
    with x hx sx dx ax
  refine le_antisymm (affineSpan_mono _ sx) (affineSpan_le.mpr ?_)
  have c := (hull μ Y x).closed_of_finiteDimensional
  apply Measure.support_subset_of_isClosed c
  apply (ae_map_iff mY.aemeasurable c.measurableSet).mpr
  filter_upwards [a] with y ay
  have h : Y y - Y x ∈ (hull μ Y x).direction := by
    rw [dx]
    exact projection_eq.mp (ay.trans ax.symm)
  have e : (Y y -ᵥ Y x) +ᵥ Y x ∈ hull μ Y x :=
    AffineSubspace.vadd_mem_of_mem_direction h (subset_affineSpan _ _ hx)
  rwa [vsub_vadd] at e

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem past_same (a : ∀ᵐ x ∂μ, hull μ Y x = affineSpan ℝ (μ.map Y).support) :
    ∀ᵐ z ∂μ.map past, affineSpan ℝ (cloud μ Y z) = affineSpan ℝ (μ.map Y).support := by
  letI := upgradeStandardBorel (Stream A)
  filter_upwards [Slice.realized (μ:=μ) past_m,Slice.conditional_ae past_m a] with z hz az
  obtain ⟨x,i,e⟩ := (hz.and az).exists
  rw [←i]
  exact e

theorem preserved (mp : MeasurePreserving (shift 1) μ μ)
    (mY : Measurable Y) (code : ∀ᵐ x ∂μ, Y x = f (x 0) (Y (shift 1 x)))
    (a : ∀ᵐ x ∂μ, hull μ Y x = affineSpan ℝ (μ.map Y).support) :
    ∀ i, μ {x | x 0 = i} ≠ 0 →
      (affineSpan ℝ (μ.map Y).support).map (f i).toAffineMap =
        affineSpan ℝ (μ.map Y).support := by
  intro i pi
  obtain ⟨x,⟨inc,eq,et,hit⟩,xi⟩ := positive_letter
    ((hull_step mp mY code).and (a.and ((mp.quasiMeasurePreserving.ae a).and (sampled μ mY)))) pi
  rw [xi,eq,et] at inc
  let L := affineSpan ℝ (μ.map Y).support
  have y : Y x ∈ L := by
    rw [show L = hull μ Y x from eq.symm]
    exact subset_affineSpan _ _ hit
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨f i (Y x),AffineSubspace.mem_map.mpr ⟨Y x,y,rfl⟩⟩ inc
  refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le inc) ?_
  rw [AffineSubspace.map_direction]
  exact (f i).linear.finrank_map_eq L.direction

end CutOverlaps.History.Junction.Span
end

/-! The affine statements in sim:lem:span. A stationary process with trivial common events suffices. The coding identity and the future readout need only hold almost surely, with no moment condition on the coded point. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Span

open Rotor
variable {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure (Path A)} {D : Path A → Set E}

open TopologicalSpace
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A] [IsProbabilityMeasure μ]
    {Y : Path A → E} {f : A → E ≃ᵃ[ℝ] E} {ρ : A → ℝ}

open ProbabilityTheory

theorem conditional_span (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : μ.map (shift 1) = μ) (tr : CommonStates.Readout.Trivial (halves μ))
    (pos : ∀ a, 0 < ρ a) (sim : ∀ a x y, dist (f a x) (f a y) = ρ a * dist x y)
    (mY : Measurable Y) (code : ∀ᵐ x ∂μ, Y x = f (x 0) (Y (shift 1 x)))
    (read : ∃ g : Stream A → E, Measurable g ∧ Y =ᵐ[μ] g ∘ future) :
    let L := affineSpan ℝ (μ.map Y).support
    (∀ᵐ z ∂μ.map past, affineSpan ℝ (condDistrib Y past μ z).support = L) ∧
    (∀ i, μ {x | x 0 = i} ≠ 0 → L.map (f i).toAffineMap = L) := by
  have mp : MeasurePreserving (shift 1) μ μ := ⟨measurable_shift _,stat⟩
  have a := same mp tr pos sim mY code read
  refine ⟨?_,preserved mp mY code a⟩
  have k := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable past_m mY
    (Density.posterior_joint (μ:=μ) past_m mY).symm
  filter_upwards [k,past_same a] with z hz e
  rw [hz,ProbabilityTheory.Kernel.map_apply _ mY]
  exact e

theorem similarities (S : Similarities A E) (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : μ.map (shift 1) = μ) (tr : CommonStates.Readout.Trivial (halves μ)) :
    let L := affineSpan ℝ (μ.map S.Y).support
    (∀ᵐ z ∂μ.map past, affineSpan ℝ (condDistrib S.Y past μ z).support = L) ∧
    (∀ i, μ {x | x 0 = i} ≠ 0 → L.map (S.f i).toAffineMap = L) := by
  refine conditional_span μ stat tr S.pos S.similarity S.measurable (ae_of_all _ S.code)
    ⟨S.Y ∘ Bridge.rightPad,S.measurable.comp Bridge.rightPad_m,ae_of_all _ ?_⟩
  intro x
  refine S.causal x (Bridge.rightPad (future x)) ?_
  funext i
  rw [future_at,future_at,Bridge.rightPad_future _ _ (by omega)]

end CutOverlaps.History.Junction.Span
end
