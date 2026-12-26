import CutOverlaps.ChainCollisions
import CutOverlaps.ComparisonTables

/-! Build the inverse collars on the supplied domain. The compact set for
one-letter inverse bounds is chosen here. No eventual charges or regions
from the separation dichotomy are inputs. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open AnalyticOverlaps.Guard DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open Canopy
open HolomorphicOverlaps.Packet

open Components Phase History History.Sets.Shield MobiusOverlaps.Cuts
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Pointwise

variable {V : Set ℂ} {J C D : ℕ}

/-- Distances strictly decrease on the domain of the states. -/
def Shrinks (φ : ι → ℂ → ℂ) (Δ : Set ℂ) : Prop :=
  ∀ i, ∀ x ∈ Δ, ∀ y ∈ Δ, x ≠ y → dist (φ i x) (φ i y) < dist x y

theorem inverse_collar [Finite ι] (dom : Neighborhood Ω Δ φ)
    (strict : Shrinks φ Δ) (pos : 0 < σ) :
    ∃ V, V ⊆ Δ ∧ ∃ sys : RegularSystem φ (closure Ω) V,
      ∃ D J, Room sys.extension D ∧ period J ≤ σ ∧
      ∀ x ∈ Ω, ∀ y : ℂ, ‖y - x‖ ≤ period J → y ∈ V := by
  obtain ⟨r,pr,sub⟩ := dom.compact.exists_cthickening_subset_open dom.outer dom.contains
  let V := cthickening r (closure Ω)
  have inside : closure Ω ⊆ interior V :=
    (self_subset_thickening pr _).trans ((subset_interior_iff_isOpen.mpr isOpen_thickening).trans
      (interior_mono (thickening_subset_cthickening _ _)))
  have sys : RegularSystem φ (closure Ω) V := RegularSystem.analytic
    dom.compact.cthickening inside
    (fun i x hx => subset_closure (dom.inside i (sub hx)))
    (fun i x hx y hy => strict i x (sub hx) y (sub hy))
    (fun i => (dom.injective i).mono sub)
    (fun i => (dom.letters i).analytic.mono sub)
    (fun i x hx => (dom.letters i).noncritical x (sub hx))
  haveI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp dom.compact
  obtain ⟨D,room⟩ := sys.extension.room
  obtain ⟨J,pJ⟩ := (Ball.periods_zero.eventually (gt_mem_nhds (lt_min pr pos))).exists
  refine ⟨V,sub,sys,D,J,room,pJ.le.trans (min_le_right _ _),?_⟩
  intro x hx y hy
  apply mem_cthickening_of_dist_le y x r _ (subset_closure hx)
  rw [dist_eq_norm]
  exact hy.trans (pJ.le.trans (min_le_left _ _))

theorem domain_lens (dom : Neighborhood Ω Δ φ) (strict : Shrinks φ Δ)
    (vis : K ⊆ Ω) (stable : ∀ i, MapsTo (φ i) K K)
    (J C D : ℕ) (small : period J ≤ σ)
    (safe : ∀ x ∈ Ω, ∀ y : ℂ, ‖y - x‖ ≤ period J → y ∈ Δ)
    (recover : ∀ (w : List ι) d k, w.length ≤ d → 0 < k → ∀ F : ℂ → ℂ,
      Zeros.Bounded Δ F ((2:ℝ)^1) →
      (∀ x ∈ K, ‖F (RealMultipliers.word φ w x)‖ ≤ period (C*(D*d+1)*k)) →
      ∀ z ∈ Ω, ‖F z‖ ≤ period k) : Nonempty (Lens φ K Ω Δ σ) := by
  refine ⟨⟨C,D,period J,period_pos _,small,History.Jet.unit J,dom.sub,vis,dom.outer,
    safe,stable,dom.maps,dom.injective,fun a => (dom.letters a).maps,?_,recover⟩⟩
  intro a x hx y hy
  rw [← dist_eq_norm,← dist_eq_norm]
  by_cases h : x = y
  · simp only [h,dist_self,le_refl]
  exact (strict a x hx y hy h).le

end CutOverlaps.Tandem
end

/-! Dyadic propagation from the image of a disk. Any interior point
can serve as its center, and the suffix may be empty. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

open Components Phase History History.Sets History.Sets.Shield MobiusOverlaps.Cuts
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Pointwise

variable {V : Set ℂ} {J C D : ℕ}

variable [Nonempty ι]

theorem suffix_disk (sys : RegularSystem φ (closure Ω) V) (room : Room sys.extension D)
    (vis : K ⊆ Ω) (stable : ∀ i, MapsTo (φ i) K K)
    (safe : ∀ x ∈ Ω, ∀ y : ℂ, ‖y-x‖ ≤ period J → y ∈ V)
    {o : ℂ} (disk : closedBall o (period J) ⊆ K)
    (a : List ι) {d : ℕ} (short : a.length ≤ d) :
    closedBall (RealMultipliers.word φ a o) (period (D*d+J)) ⊆
      RealMultipliers.word φ a '' K := by
  have ho := disk (mem_closedBall_self (period_pos _).le)
  intro z hz
  have close := mem_closedBall.mp hz
  have y : z ∈ V := by
    apply safe _ (vis (invariant_word stable a ho))
    rw [←dist_eq_norm]
    exact close.trans (History.Jet.anti (Nat.le_add_left _ _))
  let start : closure Ω := ⟨o,subset_closure (vis ho)⟩
  let target : V := ⟨z,y⟩
  have eq : ((multiply sys.extension.outer a.length (extend a.get)).map
      (sys.extension.incl start):ℂ) = RealMultipliers.word φ a o := by
    rw [←path_word]
    exact History.value_outer sys _ _ _
  have fee := Nat.mul_le_mul_left D short
  have near : dist target ((multiply sys.extension.outer a.length (extend a.get)).map
      (sys.extension.incl start)) ≤ Components.tolerance (D*a.length:ℕ) := by
    rw [Subtype.dist_eq,eq]
    exact close.trans (History.Jet.anti (fee.trans (Nat.le_add_right _ _)))
  obtain ⟨w,ew,hw⟩ := room.lift _ _ _ _ near
  rw [Subtype.dist_eq,Subtype.dist_eq,eq] at hw
  refine ⟨w,disk (mem_closedBall.mpr ?_),?_⟩
  · refine hw.trans ((mul_le_mul_of_nonneg_left close (by positivity)).trans ?_)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) fee)
      (period_pos _).le).trans_eq ?_
    rw [period,period,tolerance_cost,Nat.cast_add,add_sub_cancel_left]
  rw [←path_word,←History.value_outer sys _ _ w]
  exact congrArg Subtype.val ew

theorem local_disk_lens [Finite ι] (dom : Neighborhood Ω Δ φ) (strict : Shrinks φ Δ)
    (conn : IsPreconnected Ω) (vis : K ⊆ Ω) (stable : ∀ i, MapsTo (φ i) K K)
    (inside : (interior K).Nonempty) (pos : 0 < σ) : Nonempty (Lens φ K Ω Δ σ) := by
  obtain ⟨o,ho⟩ := inside
  obtain ⟨β,pβ,ball⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp ho)
  obtain ⟨V,sub,sys,D,J,room,small,safe⟩ :=
    inverse_collar dom strict (lt_min pos pβ)
  have disk := (closedBall_subset_closedBall (small.trans (min_le_right _ _))).trans ball
  have live : Ω.Nonempty := ⟨o,vis (interior_subset ho)⟩
  obtain ⟨C,_,rate⟩ := disk_transfer dom.compact conn.closure live.closure
    (dom.contains.trans (subset_interior_iff_isOpen.mpr dom.outer)) 1
  have transfer : Context.Transfer (closure Ω) Δ 1 0 C := rate
  have narrow := Context.Transfer.raise (J := J) transfer (le_refl C)
  refine domain_lens dom strict vis stable J (C*(J+1)) D (small.trans (min_le_left _ _))
    (fun x hx y hy => sub (safe x hx y hy)) ?_
  intro w d k len pk F bound tiny z hz
  apply narrow (D*d) k pk _
    (subset_closure (vis (invariant_word stable w (interior_subset ho)))) F bound _ z
    (subset_closure hz)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := suffix_disk sys room vis stable safe disk w len hy
  exact tiny x hx

end CutOverlaps.Tandem
end

/-! A real trace on the unit interval is enough. No choice of generators
or auxiliary pressure data enters the comparison argument. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

open Components Phase History History.Sets History.Sets.Shield MobiusOverlaps.Cuts
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Pointwise

variable {V : Set ℂ} {J C D : ℕ}

variable [Nonempty ι]

theorem suffix_segment (dom : Neighborhood Ω Δ φ)
    (sys : RegularSystem φ (closure Ω) V) (room : Room sys.extension D)
    (vis : Lift.line unitInterval ⊆ Ω)
    (stable : ∀ i, MapsTo (φ i) (Lift.line unitInterval) (Lift.line unitInterval))
    (a : List ι) {d : ℕ} (short : a.length ≤ d) :
    ∃ r : ℝ, (r:ℂ) ∈ Ω ∧ ∀ y ∈ Icc r (r+period (D*d)),
      (y:ℂ) ∈ RealMultipliers.word φ a '' (Lift.line unitInterval) := by
  let F := RealMultipliers.word φ a
  let h (x : ℝ) := (F x).re
  have included : MapsTo Complex.ofReal (unitInterval : Set ℝ) (Lift.line unitInterval) :=
    fun _ hx => mem_image_of_mem _ hx
  have read (x : ℝ) (hx : x ∈ unitInterval) : F x = (h x : ℂ) := by
    have h' : F x ∈ Lift.line unitInterval := invariant_word stable a (included hx)
    obtain ⟨y,_,hy⟩ := h'
    unfold h
    rw [←hy,Complex.ofReal_re]
  have cont : ContinuousOn F Δ := by
    have regular := HolomorphicOverlaps.Regular.words dom.letters a.reverse
    rw [RealMultipliers.OpenFamily.field_word,List.reverse_reverse] at regular
    exact regular.analytic.continuousOn
  have connected : IsPreconnected (h '' (unitInterval : Set ℝ)) := by
    apply isPreconnected_Icc.image
    exact Complex.continuous_re.comp_continuousOn
      (cont.comp Complex.continuous_ofReal.continuousOn
        (included.mono_right (vis.trans dom.sub)))
  have hit : MapsTo Complex.ofReal (h '' (unitInterval : Set ℝ))
      (RealMultipliers.word φ a '' Lift.line unitInterval) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,included hx,read x hx⟩
  have sub := (invariant_word stable a).image_subset.trans vis
  have h0 : (0:ℝ) ∈ unitInterval := by simp
  have h1 : (1:ℝ) ∈ unitInterval := by simp
  have low : 1 ≤ (2:ℝ)^(D*d) * dist (h 0) (h 1) := by
    have raw := room.word_lower a.length (extend a.get)
      ⟨_,sys.sub (subset_closure (vis (included h0)))⟩
      ⟨_,sys.sub (subset_closure (vis (included h1)))⟩
    change dist ((0:ℝ):ℂ) ((1:ℝ):ℂ) ≤ (2:ℝ)^(D*a.length) *
      dist (((multiply sys.outer a.length (extend a.get)).map _):ℂ)
        (((multiply sys.outer a.length (extend a.get)).map _):ℂ) at raw
    rw [History.value_outer,History.value_outer,path_word] at raw
    change dist ((0:ℝ):ℂ) ((1:ℝ):ℂ) ≤ (2:ℝ)^(D*a.length) *
      dist (F (0:ℝ)) (F (1:ℝ)) at raw
    rw [read _ h0,read _ h1,Complex.isometry_ofReal.dist_eq,Complex.isometry_ofReal.dist_eq] at raw
    norm_num at raw
    exact raw.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left _ short)) dist_nonneg)
  have gap : period (D*d) ≤ dist (h 0) (h 1) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(D*d))
    rw [period,tolerance_cost,sub_self,tolerance,neg_zero,Real.rpow_zero]
    exact low
  have left := mem_image_of_mem h h0
  have right := mem_image_of_mem h h1
  rw [Real.dist_eq] at gap
  rcases le_total (h 0) (h 1) with le|le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)] at gap
    exact ⟨h 0,sub (hit left),fun _ hy => hit
      (connected.Icc_subset left right ⟨hy.1,hy.2.trans (by linarith only [gap])⟩)⟩
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at gap
  exact ⟨h 1,sub (hit right),fun _ hy => hit
    (connected.Icc_subset right left ⟨hy.1,hy.2.trans (by linarith only [gap])⟩)⟩

theorem local_line_lens [Finite ι] (dom : Neighborhood Ω Δ φ) (strict : Shrinks φ Δ)
    (conn : IsPreconnected Ω) (vis : Lift.line unitInterval ⊆ Ω)
    (stable : ∀ i, MapsTo (φ i) (Lift.line unitInterval) (Lift.line unitInterval))
    (pos : 0 < σ) : Nonempty (Lens φ (Lift.line unitInterval) Ω Δ σ) := by
  obtain ⟨V,sub,sys,D,J,room,small,safe⟩ := inverse_collar dom strict pos
  have live : Ω.Nonempty := ⟨_,vis ⟨0,by simp,rfl⟩⟩
  obtain ⟨C,_,rate⟩ := varying dom.compact conn.closure live.closure
    (dom.contains.trans (subset_interior_iff_isOpen.mpr dom.outer)) 1
  refine domain_lens dom strict vis stable J C D small
    (fun x hx y hy => sub (safe x hx y hy)) ?_
  intro w d k len pk F bound tiny z hz
  obtain ⟨r,hr,hit⟩ := suffix_segment dom sys room vis stable w len
  apply rate (D*d) k pk _ (subset_closure hr) F bound _ z (subset_closure hz)
  intro y hy
  obtain ⟨x,hx,eq⟩ := hit y hy
  rw [←eq]
  exact tiny x hx

end CutOverlaps.Tandem
end

/-! Reindexing only uses the chart inverse on the inner region. Thus
neither a change in the outer collar nor a different extension of an
analytic letter changes the comparison identities. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

variable {D : Set ℂ} {ψ : ι → ℂ → ℂ}

lemma Route.change {w : List (Packet ι)} {x : ℂ} (p : Route Ω φ m w x)
    (maps : ∀ i, MapsTo (φ i) Ω Ω) (same : ∀ i, EqOn (φ i) (ψ i) Ω) :
    Route Ω ψ m w x := by
  have eq (a : List ι) : EqOn (AnalyticOverlaps.Field.word φ a)
      (AnalyticOverlaps.Field.word ψ a) Ω := by
    induction a with
    | nil => exact fun _ _ => rfl
    | cons i a ih =>
      intro z hz
      change AnalyticOverlaps.Field.word φ a (φ i z) = AnalyticOverlaps.Field.word ψ a (ψ i z)
      exact (ih (maps i hz)).trans (congrArg _ (same i hz))
  induction w generalizing x with
  | nil => exact p
  | cons i w ih =>
    rw [Route] at p ⊢
    obtain ⟨a,b,c,d,h⟩ := p
    exact ⟨a,b,c,(eq i.den h.start).symm.trans (d.trans (eq i.num a)),ih h⟩

lemma Table.change (d : Table Ω K φ m A b u W e)
    (maps : ∀ i, MapsTo (φ i) Ω Ω) (same : ∀ i, EqOn (φ i) (ψ i) Ω) :
    Table Ω K ψ m A b u W e :=
  ⟨d.ports,d.disks,d.reverse,d.collar,fun s x hx => (d.route s x hx).change maps same⟩

lemma Table.restrict_chart (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (chart : ConformalMap Δ H) (small : ConformalMap D H) (sub : Ω ⊆ Δ)
    (inner : Ω ⊆ D) (maps : ∀ i, MapsTo (φ i) Ω Ω) :
    Table (H '' Ω) (H '' K) (reindex D H φ) m A b u W e := by
  apply d.change (fun i => chart.maps_rechart sub (maps i))
  rintro i _ ⟨z,hz,rfl⟩
  exact (chart.rechart_at (φ i) (sub hz)).trans (small.rechart_at (φ i) (inner hz)).symm

theorem Table.connected (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (chart : ConformalMap Δ H) (sub : Ω ⊆ Δ) : IsPreconnected Ω := by
  have inv : LeftInvOn (Function.invFunOn H Δ) H Ω :=
    fun _ hx => chart.injective.leftInvOn_invFunOn (sub hx)
  have h := d.disks.conn.image (Function.invFunOn H Δ)
    (chart.inverse_analytic.continuousOn.mono (image_mono sub))
  rwa [inv.image_image] at h

theorem Every.enlarge (f : Every φ K Δ m) (sub : Δ ⊆ D) : Every φ K D m := by
  intro U _ _ sp q h
  obtain ⟨C,pC,c,pc,δ,pδ,apply⟩ := f U sp q h
  refine ⟨C,pC,c,pc,δ,pδ,?_⟩
  intro n script S E sel big Z good
  apply apply n script S E sel big Z
  intro x hx
  obtain ⟨R,r,a⟩ := good x hx
  exact ⟨R,⟨fun z hz => r.initial z (sub hz),
    fun i hi z hz => r.small i hi z (sub hz),
    fun i hi => (r.smooth i hi).mono sub,
    fun i z hz => r.step i z (sub hz)⟩,a⟩

end CutOverlaps.Tandem
end

/-! Choose the proof collar inside the actual state domain after the table
has been fixed. This avoids any required ratio between the two tube widths. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

open Components

/-- A connected inner region will be supplied by the comparison geometry.
No invariance is assumed of a larger domain on which the states are given. -/
structure Collar (Ω Δ : Set ℂ) (φ : ι → ℂ → ℂ) (H : ℂ → ℂ) : Prop where
  open_inner : IsOpen Ω
  compact : IsCompact (closure Ω)
  sub : closure Ω ⊆ Δ
  chart : ConformalMap Δ H
  analytic : ∀ i, AnalyticOnNhd ℂ (φ i) Δ
  injective : ∀ i, InjOn (φ i) Δ
  strict : Shrinks φ Δ
  into : ∀ i, MapsTo (φ i) (closure Ω) Ω

/-- A smaller outer region may be chosen after the table and inside
any supplied neighborhood of the closure of the graph region. -/
structure Buffer (Ω Δ O : Set ℂ) (φ : ι → ℂ → ℂ) (H : ℂ → ℂ) where
  D : Set ℂ
  V : Set ℂ
  small : D ⊆ Δ
  states : D ⊆ O
  domain : Neighborhood Ω D φ
  chart : ConformalMap D H
  compact : IsCompact (closure D)
  system : RegularSystem φ (closure D) V

variable {O : Set ℂ}

theorem Collar.buffer [Finite ι] (h : Collar Ω Δ φ H)
    (conn : IsPreconnected Ω) (live : Ω.Nonempty) (states : closure Ω ⊆ interior O) :
    Nonempty (Buffer Ω Δ O φ H) := by
  let S := Δ ∩ interior O ∩ ⋂ i, Δ ∩ φ i ⁻¹' Ω
  have op : IsOpen S := (h.chart.domain.inter isOpen_interior).inter
    (isOpen_iInter_of_finite fun i =>
      (h.analytic i).continuousOn.isOpen_inter_preimage h.chart.domain h.open_inner)
  have sub : closure Ω ⊆ S := fun _ hz =>
    ⟨⟨h.sub hz,states hz⟩,mem_iInter.mpr fun i => ⟨h.sub hz,h.into i hz⟩⟩
  obtain ⟨r,pr,buffer⟩ := h.compact.exists_cthickening_subset_open op sub
  obtain ⟨x,hx⟩ := live
  let V := cthickening r (closure Ω)
  let D := connectedComponentIn (thickening (r/2) (closure Ω)) x
  have openD : IsOpen D := isOpen_thickening.connectedComponentIn
  have inside : closure Ω ⊆ D := conn.closure.subset_connectedComponentIn
    (subset_closure hx) (self_subset_thickening (half_pos pr) _)
  have zone : closure D ⊆ interior V := by
    apply (closure_mono (connectedComponentIn_subset _ _)).trans
    rw [closure_thickening (half_pos pr)]
    exact (cthickening_subset_thickening' pr (half_lt_self pr) _).trans
      ((subset_interior_iff_isOpen.mpr isOpen_thickening).trans
        (interior_mono (thickening_subset_cthickening _ _)))
  have inV : closure D ⊆ V := zone.trans interior_subset
  have toV : D ⊆ V := subset_closure.trans inV
  have outer : V ⊆ Δ := fun _ hz => (buffer hz).1.1
  have small := toV.trans outer
  have state : D ⊆ O := fun _ hz => interior_subset (buffer (toV hz)).1.2
  have maps (i) : MapsTo (φ i) V Ω :=
    fun _ hz => (mem_iInter.mp (buffer hz).2 i).2
  have returns (i) : MapsTo (φ i) D Ω := (maps i).mono_left toV
  have includeΩ : Ω ⊆ D := subset_closure.trans inside
  have nz (i) (z : ℂ) (hz : z ∈ Δ) : deriv (φ i) z ≠ 0 :=
    RealMultipliers.no_critical h.chart.domain (h.analytic i) (h.injective i) hz
  have compactV : IsCompact V := h.compact.cthickening
  have neighborhood : Neighborhood Ω D φ :=
    ⟨h.open_inner,h.compact,openD,isPreconnected_connectedComponentIn,inside,
      fun i => ⟨(h.analytic i).mono small,(returns i).mono_right includeΩ,
        fun z hz => nz i z (small hz)⟩,
      fun i => (h.injective i).mono small,returns⟩
  have chart : ConformalMap D H :=
    ⟨openD,h.chart.analytic.mono small,fun z hz => h.chart.regular z (small hz),
      h.chart.injective.mono small⟩
  have sys : RegularSystem φ (closure D) V := RegularSystem.analytic compactV zone
    (fun i => (maps i).mono_right (includeΩ.trans subset_closure))
    (fun i y hy z hz => h.strict i y (outer hy) z (outer hz))
    (fun i => (h.injective i).mono outer)
    (fun i => (h.analytic i).mono outer)
    (fun i z hz => nz i z (outer hz))
  exact ⟨D,V,small,state,neighborhood,chart,compactV.of_isClosed_subset isClosed_closure inV,sys⟩

theorem Collar.shrink (h : Collar Ω Δ φ H) (r : Buffer Ω Δ O φ H) :
    Shrinks φ r.D :=
  fun i x hx y hy => h.strict i x (r.small hx) y (r.small hy)

theorem Table.buffered (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (h : Collar Ω Δ φ H) (r : Buffer Ω Δ O φ H) :
    Table (H '' Ω) (H '' K) (reindex r.D H φ) m A b u W e :=
  d.restrict_chart h.chart r.chart (subset_closure.trans h.sub) r.domain.sub r.domain.maps

end CutOverlaps.Tandem
end

/-! Fixed-length two-history bound for both observation sets. The comparison
coordinate and every comparison list are prescribed before choosing the law. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

variable {O : Set ℂ}

theorem Collar.tube (compact : IsCompact K) (r : ℝ) (pr : 0 < r)
    (chart : ConformalMap Δ H) (inside : cthickening r K ⊆ Δ)
    (an : ∀ i, AnalyticOnNhd ℂ (φ i) Δ) (inj : ∀ i, InjOn (φ i) Δ)
    (strict : Shrinks φ Δ) (stable : ∀ i, MapsTo (φ i) K K) :
    Collar (thickening r K) Δ φ H := by
  refine ⟨isOpen_thickening,by rw [closure_thickening pr]; exact compact.cthickening,
    by rwa [closure_thickening pr],chart,an,inj,strict,?_⟩
  intro i x hx
  rw [closure_thickening pr] at hx
  have outer := inside hx
  rw [compact.cthickening_eq_biUnion_closedBall pr.le] at hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  apply mem_thickening_iff.mpr
  refine ⟨_,stable i hy,?_⟩
  by_cases h : x = y
  · rwa [h,dist_self]
  exact (strict i _ outer _ (inside (self_subset_cthickening _ hy)) h).trans_le
    (mem_closedBall.mp hxy)

theorem Table.id_chart (d : Table Ω K φ m A b u W e)
    (sub : Ω ⊆ Δ) (maps : ∀ i, MapsTo (φ i) Ω Ω) :
    Table (id '' Ω) (id '' K) (reindex Δ id φ) m A b u W e := by
  rw [image_id,image_id]
  apply d.change maps
  intro i x hx
  change φ i x = φ i (Function.invFunOn id Δ (id x))
  rw [(injOn_id Δ).leftInvOn_invFunOn (sub hx)]

variable [Finite ι] [Nonempty ι] [Fintype κ] {n : ℕ}

theorem Table.holomorphic
    (d : Table (H '' Ω) (H '' K) (reindex Δ H φ) m A b u W e)
    (h : Collar Ω Δ φ H) (vis : K ⊆ Ω) (stable : ∀ i, MapsTo (φ i) K K)
    (inter : (interior K).Nonempty) (states : closure Ω ⊆ interior O)
    (le : m ≤ n) : Every φ K O n := by
  have conn := d.connected h.chart (subset_closure.trans h.sub)
  obtain ⟨r⟩ := h.buffer conn ((inter.mono interior_subset).mono vis) states
  obtain ⟨W',table⟩ := (d.buffered h r).longer le
  apply Every.enlarge _ r.states
  exact table.every r.domain r.chart vis (Classical.arbitrary ι)
    (fun _ pos => local_disk_lens r.domain (h.shrink r) conn vis stable inter pos)

theorem Table.interval
    (d : Table (H '' Ω) (H '' Lift.line unitInterval) (reindex Δ H φ) m A b u W e)
    (h : Collar Ω Δ φ H) (vis : Lift.line unitInterval ⊆ Ω)
    (stable : ∀ i, MapsTo (φ i) (Lift.line unitInterval) (Lift.line unitInterval))
    (states : closure Ω ⊆ interior O) (le : m ≤ n) :
    Every φ (Lift.line unitInterval) O n := by
  have conn := d.connected h.chart (subset_closure.trans h.sub)
  have live : Ω.Nonempty := ⟨_,vis ⟨0,by simp,rfl⟩⟩
  obtain ⟨r⟩ := h.buffer conn live states
  obtain ⟨W',table⟩ := (d.buffered h r).longer le
  apply Every.enlarge _ r.states
  exact table.every r.domain r.chart vis (Classical.arbitrary ι)
    (fun _ pos => local_line_lens r.domain (h.shrink r) conn vis stable pos)

theorem Table.plane (d : Table Ω K φ m A b u W e)
    (op : IsOpen Ω) (compact : IsCompact (closure Ω))
    (outer : IsOpen Δ) (sub : closure Ω ⊆ Δ)
    (an : ∀ i, AnalyticOnNhd ℂ (φ i) Δ) (inj : ∀ i, InjOn (φ i) Δ)
    (strict : Shrinks φ Δ) (into : ∀ i, MapsTo (φ i) Δ K)
    (vis : K ⊆ Ω) (inter : (interior K).Nonempty)
    (states : closure Ω ⊆ interior O) (le : m ≤ n) : Every φ K O n := by
  have zone := subset_closure.trans sub
  have h : Collar Ω Δ φ id :=
    ⟨op,compact,sub,⟨outer,analyticOnNhd_id,by intro z hz; simp,injOn_id _⟩,an,inj,strict,
      fun i => ((into i).mono_left sub).mono_right vis⟩
  have table := d.id_chart zone (fun i => ((into i).mono_left zone).mono_right vis)
  exact table.holomorphic h vis (fun i => (into i).mono_left (vis.trans zone)) inter states le

theorem Table.tube {r : ℝ}
    (d : Table (H '' thickening r (Lift.line unitInterval)) (H '' Lift.line unitInterval)
      (reindex Δ H φ) m A b u W e)
    (pr : 0 < r) (chart : ConformalMap Δ H)
    (inside : cthickening r (Lift.line unitInterval) ⊆ Δ)
    (an : ∀ i, AnalyticOnNhd ℂ (φ i) Δ) (inj : ∀ i, InjOn (φ i) Δ)
    (strict : Shrinks φ Δ)
    (stable : ∀ i, MapsTo (φ i) (Lift.line unitInterval) (Lift.line unitInterval))
    (states : cthickening r (Lift.line unitInterval) ⊆ interior O)
    (le : m ≤ n) : Every φ (Lift.line unitInterval) O n := by
  have h := Collar.tube (Lift.line_compact (show IsCompact (unitInterval : Set ℝ) from
    isCompact_Icc)) r pr chart inside an inj strict stable
  exact d.interval h (self_subset_thickening pr _) stable
    (by rwa [closure_thickening pr]) le

end CutOverlaps.Tandem
end

/-! §4.2.2 at the exact supplied length, or any longer length. The law is
on spellings even when different spellings give the same map. The geometric
constant is chosen before the strictly positive slot law. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.Tandem

variable {ι κ : Type*} {A : Layout κ} {b : κ → κ} {u : Bool → κ}
    {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
    {g : κ → ℂ → ℂ} {W : κ → List (Packet ι)} {m : ℕ}
    {δ e a B M η ε σ t : ℝ}
open HolomorphicOverlaps.Packet

open DistinctPressure DistinctPressure.PacketGain DistinctPressure.Pressure
open DistinctPressure.Pressure.Interval
open Components Phase MobiusOverlaps.Cuts MeasureTheory ProbabilityTheory History.Cylinder

variable [Fintype ι] [Nonempty ι] {G : Generators ι} {ℓ N : ℕ}

private theorem reserve_at (r : Atlas G) (hℓ : 0 < ℓ)
    (rates : ∀ (U : Type) [Fintype U] [Nonempty U] [DecidableEq U] (c : Coding ι U ℓ),
      ∃ σ > 0, ∃ M : ℕ, 0 < M ∧ ∃ cost > 0,
        Charge r.Ω (Lift.line unitInterval) (c.map r.φ) σ M cost) :
    ∃ (z : r.Reserve) (e : Word ι ℓ ≃ z.S.A), Rows.Spells z.S e := by
  let i := Classical.arbitrary ι
  let n := Fintype.card (Word ι ℓ)
  letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : Word ι ℓ ≃ Fin n := Fintype.equivFin _
  choose f hf using fun u => r.spelling_at i e u
  let S : SlotLaw G := { A := Fin n, ν := coin n, length := ℓ, positive := hℓ, spell := f }
  obtain ⟨δ,hδ,M,hM,c,hc,price⟩ := rates (Fin n) (History.codec i e)
  obtain ⟨fees⟩ := r.fees hδ
  let z : r.Reserve := ⟨S,δ,M,c,hM,hc,fees,(History.codec i e).map r.φ,hf,by
    intro inst
    rw [Subsingleton.elim inst (instDecidableEqFin n)]
    exact price,by
    intro u
    change (coin n).real {u} = (Fintype.card (Fin n):ℝ)⁻¹
    rw [measureReal_def,coin,uniformOn_univ]
    simp⟩
  refine ⟨z,e,rfl,?_⟩
  intro u x
  apply Complex.ofReal_injective
  have hx : (x.val:ℂ) ∈ r.Δ := r.domain.sub (r.eye ⟨_,x.property,rfl⟩)
  have h := z.spells u hx
  have map : z.B u = composeMaps r.φ ℓ (extend (e.symm u)) := by
    change (History.codec i e).map r.φ u = _
    rw [← History.word_at]
    simp only [Coding.map,History.codec,History.letters,read_extend]
  rw [map,r.trace_at,r.trace.words G.mapsTo _ _ x.property] at h
  exact h.symm

theorem Table.many [Fintype κ]
    (d : Table (H '' Ω) (H '' Lift.line unitInterval) (reindex Δ H φ) m A b u W e)
    (h : Collar Ω Δ φ H) (vis : Lift.line unitInterval ⊆ Ω)
    (trace : Lift.Trace G.map φ unitInterval) (le : m ≤ ℓ) (hp : 0 < N) :
    ∃ (S : SlotLaw G) (s : Word ι ℓ ≃ S.A), Rows.Spells S s ∧
      ∃ C : ℕ, 0 < C ∧ ∀ q : S.A → ℝ, Full q → ∃ c > 0, Rows.Estimate S N q C c := by
  have conn := d.connected h.chart (subset_closure.trans h.sub)
  have live : Ω.Nonempty := ⟨_,vis ⟨0,by simp,rfl⟩⟩
  obtain ⟨r⟩ := h.buffer conn live
    (h.sub.trans (subset_interior_iff_isOpen.mpr h.chart.domain))
  have seed := d.buffered h r
  obtain ⟨w,table⟩ := seed.longer le
  let v : Atlas G := ⟨φ,Ω,r.D,closure r.D,r.V,trace,vis,r.domain,conn,subset_closure,
    r.compact,r.domain.connected.closure,r.system,
    seed.charges r.domain r.chart vis⟩
  obtain ⟨z,s,letters⟩ := reserve_at v table.positive
    (fun _ _ _ _ c => table.charge r.domain r.chart vis c)
  refine ⟨z.S,s,letters,_,Rows.constant_pos z N,?_⟩
  intro q hq
  obtain ⟨a⟩ := hq.mix
  refine ⟨_,a.rate_pos z.pay,?_⟩
  intro X Y T _ _ n m d L t u early late D N B R p ρ hp' total hr ok
  exact Rows.variable_slots D B R hq hp a p ρ hp' total hr early late ok

theorem Table.many_tube [Fintype κ] {r : ℝ}
    (d : Table (H '' thickening r (Lift.line unitInterval)) (H '' Lift.line unitInterval)
      (reindex Δ H φ) m A b u W e)
    (pr : 0 < r) (chart : ConformalMap Δ H)
    (inside : cthickening r (Lift.line unitInterval) ⊆ Δ)
    (an : ∀ i, AnalyticOnNhd ℂ (φ i) Δ) (inj : ∀ i, InjOn (φ i) Δ)
    (strict : Shrinks φ Δ) (trace : Lift.Trace G.map φ unitInterval) (le : m ≤ ℓ) :
    ∃ (S : SlotLaw G) (s : Word ι ℓ ≃ S.A), Rows.Spells S s ∧
      ∃ C : ℕ, 0 < C ∧ ∀ q : S.A → ℝ, Full q →
        ∃ c > 0, Rows.Estimate S (Fintype.card ι) q C c := by
  have h := Collar.tube (Lift.line_compact (show IsCompact (unitInterval : Set ℝ) from
    isCompact_Icc)) r pr chart inside an inj strict (trace.forward G.mapsTo)
  exact d.many h (self_subset_thickening pr _) trace le Fintype.card_pos

end CutOverlaps.Tandem
end
