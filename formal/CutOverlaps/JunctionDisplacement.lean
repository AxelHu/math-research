import CutOverlaps.JunctionBumps
import CutOverlaps.JunctionCodings

/-! Normalize a displacement on the direction of the conditional support.
The linear part vanishes on its orthogonal complement. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] E)

def pool (V : Submodule ℝ E) : Set (Form E) :=
  {u | ‖u‖ = 1 ∧ ∀ x ∈ Vᗮ, u.2 x = 0}

def signal (o : E) (u : Form E) (x : E) := min ‖u.1 + u.2 (x-o)‖ 1

theorem pool_compact (V : Submodule ℝ E) : IsCompact (pool V) := by
  have e : pool V = Metric.sphere 0 1 ∩
      ⋂ x ∈ Vᗮ, {u : Form E | u.2 x = 0} := by
    ext u
    simp [pool]
  rw [e]
  exact (isCompact_sphere _ _).inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_snd.clm_apply continuous_const) continuous_const)

omit [FiniteDimensional ℝ E] in
theorem signal_cont (o : E) :
    Continuous (fun z : Form E × E => signal o z.1 z.2) :=
  (continuous_fst.fst.add
    (continuous_fst.snd.clm_apply (continuous_snd.sub continuous_const))).norm.min continuous_const

omit [FiniteDimensional ℝ E] in
theorem signal_range (o : E) (u : Form E) (x : E) : signal o u x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (norm_nonneg _) zero_le_one,min_le_right _ _⟩

theorem visible {U : Set E} (ne : U.Nonempty) (o : E) {u : Form E}
    (hu : u ∈ pool (affineSpan ℝ U).direction) :
    ∃ x ∈ U, 0 < signal o u x := by
  obtain ⟨y,hy⟩ := ne
  by_contra! bad
  have vanish (x) (hx : x ∈ U) : u.1 + u.2 (x-o) = 0 := by
    have h := bad x hx
    exact norm_eq_zero.mp (le_antisymm ((min_le_iff.mp h).resolve_right (by norm_num))
      (norm_nonneg _))
  have sub : (affineSpan ℝ U).direction ≤ LinearMap.ker u.2.toLinearMap := by
    rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ hy,Submodule.span_le,
      Set.subset_def]
    rintro _ ⟨x,hx,rfl⟩
    change u.2 (x-y) = 0
    rw [show x-y = (x-o)-(y-o) by abel,map_sub,sub_eq_zero]
    exact add_left_cancel ((vanish _ hx).trans (vanish _ hy).symm)
  have all : ⊤ ≤ LinearMap.ker u.2.toLinearMap := by
    have e : (affineSpan ℝ U).direction ⊔ (affineSpan ℝ U).directionᗮ = ⊤ :=
      Submodule.sup_orthogonal_of_hasOrthogonalProjection
    rw [←e]
    exact sup_le sub (fun x hx => hu.2 x hx)
  have zero (z) : u.2 z = 0 := all (Submodule.mem_top (R := ℝ) (x := z))
  have a := vanish y hy
  rw [zero,add_zero] at a
  have e : u = 0 := Prod.ext a (ContinuousLinearMap.ext zero)
  have h := hu.1
  simp [e] at h

end Detect

end CutOverlaps.History.Junction
end

/-! The conditional expected truncated displacement is continuous on normalized affine maps. Its minimum is positive under a full affine span hypothesis. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

variable [MeasurableSpace E] [BorelSpace E]

def mean (μ : Measure E) (o : E) (u : Form E) := ∫ x, signal o u x ∂μ

omit [FiniteDimensional ℝ E] in
theorem signal_m (o : E) (u : Form E) : Measurable (signal o u) :=
  ((signal_cont o).comp (continuous_const.prodMk continuous_id)).measurable

omit [FiniteDimensional ℝ E] in
theorem mean_cont (μ : Measure E) [IsProbabilityMeasure μ] (o : E) :
    Continuous (mean μ o) := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun u => (signal_m o u).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun x => ?_) (integrable_const _)
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (signal_range _ _ _).1]
    exact (signal_range _ _ _).2
  exact (signal_cont o).comp (continuous_id.prodMk continuous_const)

theorem mean_pos (μ : Measure E) [IsProbabilityMeasure μ] (o : E) (u : Form E)
    (hu : u ∈ pool (affineSpan ℝ μ.support).direction) :
    0 < mean μ o u := by
  have it : Integrable (signal o u) μ := Bridge.Seam.bound_int (signal_m o u)
    (fun _ => (signal_range _ _ _).1) (fun _ => (signal_range _ _ _).2)
  apply (integral_pos_iff_support_of_nonneg (fun x => (signal_range _ _ _).1) it).mpr
  obtain ⟨x,hx,pos⟩ := visible (Measure.nonempty_support (show μ ≠ 0 from fun eq => by have h := measure_univ (μ := μ); rw [eq] at h; simp at h)) o hu
  apply (Measure.mem_support_iff_forall x).mp hx
  have cont : Continuous (signal o u) := (signal_cont o).comp
    (continuous_const.prodMk continuous_id)
  exact mem_of_superset (cont.continuousAt.preimage_mem_nhds (lt_mem_nhds pos))
    fun y hy => (show 0 < signal o u y from hy).ne'

theorem mean_floor (μ : Measure E) [IsProbabilityMeasure μ] (o : E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ pool (affineSpan ℝ μ.support).direction, δ ≤ mean μ o u := by
  by_cases ne : (pool (affineSpan ℝ μ.support).direction).Nonempty
  · obtain ⟨u,hu,h⟩ := (pool_compact _).exists_isMinOn ne (mean_cont μ o).continuousOn
    exact ⟨_,mean_pos μ o u hu,fun _ hv => h hv⟩
  exact ⟨1,one_pos,fun u hu => (ne ⟨u,hu⟩).elim⟩

end Detect

end CutOverlaps.History.Junction
end

/-! One measurable set of pasts gives a common test strength for the entire compact family. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

variable [MeasurableSpace E] [BorelSpace E]
    {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Law A} {S : Similarities A E}

omit [FiniteDimensional ℝ E] in
theorem conditional_mean (S : Similarities A E) (p : Law A) (o : E)
    (u : Form E) (z : Stream A) :
    mean (S.pointLaw p z) o u = ∫ x, signal o u (S.Y x) ∂p.fresh z :=
  integral_map S.measurable.aemeasurable (signal_m o u).aestronglyMeasurable

omit [FiniteDimensional ℝ E] in
theorem mean_meas (S : Similarities A E) (p : Law A) (o : E) (u : Form E) :
    Measurable (fun z => mean (S.pointLaw p z) o u) := by
  simp_rw [conditional_mean]
  exact (((signal_m o u).comp S.measurable).stronglyMeasurable.integral_kernel
    (κ := p.fresh)).measurable

def ready (S : Similarities A E) (p : Law A) (o : E) (δ : ℝ) :=
  {z | ∀ u ∈ pool (S.carrier p).direction, δ ≤ mean (S.pointLaw p z) o u}

theorem ready_m (S : Similarities A E) (p : Law A) (o : E) (δ : ℝ) :
    MeasurableSet (ready S p o δ) := by
  let K := pool (S.carrier p).direction
  obtain ⟨D,hD,dense⟩ := TopologicalSpace.exists_countable_dense K
  have eq : ready S p o δ =
      ⋂ u ∈ D, {z | δ ≤ mean (S.pointLaw p z) o u.val} := by
    ext z
    simp only [ready,mem_setOf_eq,mem_iInter]
    refine ⟨fun h u _ => h _ u.property,fun h u hu => ?_⟩
    let B := {a : K | δ ≤ mean (S.pointLaw p z) o a.val}
    have cl : IsClosed B := isClosed_le continuous_const
      ((mean_cont _ _).comp continuous_subtype_val)
    have sub : D ⊆ B := fun a ha => h a ha
    exact closure_minimal sub cl (dense (⟨u,hu⟩ : K))
  rw [eq]
  exact MeasurableSet.biInter hD fun u _ => measurableSet_le measurable_const (mean_meas _ _ _ _)

theorem enough_pasts (d : IntegrableWords p S) (o : E) {ζ : ℝ} (pz : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ p.pasts.real (ready S p o δ)ᶜ ≤ ζ := by
  let a := fun n : ℕ => 1/((n:ℝ)+1)
  let B := fun n => (ready S p o (a n))ᶜ
  have m (n) : MeasurableSet (B n) := (ready_m _ _ _ _).compl
  have h : Tendsto (fun n => ∫ z, Bridge.bit (B n) z ∂p.pasts) atTop (𝓝 0) := by
    rw [←integral_zero (μ := p.pasts) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (Bridge.bit_m (m n)).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs];exact Bridge.bit_abs _ _
    filter_upwards [d.full_span] with z hz
    obtain ⟨δ,pos,fit⟩ := mean_floor (S.pointLaw p z) o
    rw [hz] at fit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds pos)] with n le
    have no : z ∉ B n := not_not.mpr fun u hu => le.le.trans (fit u hu)
    simp [Bridge.bit,no]
  obtain ⟨n,low⟩ := (h.eventually (gt_mem_nhds pz)).exists
  exact ⟨a n,by unfold a;positivity,by simpa [Bridge.bit,integral_indicator (m n),B] using low.le⟩

end Detect

end CutOverlaps.History.Junction
end

/-! A clipped first moment gives a common positive lower probability on each admissible row. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

variable [MeasurableSpace E] [BorelSpace E]
    {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Law A} {S : Similarities A E}

def hit (S : Similarities A E) (o : E) (u : Form E) (a : ℝ) :=
  {x | a * ‖u‖ ≤ ‖u.1 + u.2 (S.Y x-o)‖}

omit [FiniteDimensional ℝ E] [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem hit_m (S : Similarities A E) (o : E) (u : Form E) (a : ℝ) :
    MeasurableSet (hit S o u a) :=
  measurableSet_le measurable_const
    ((continuous_const.add (u.2.continuous.comp
      (continuous_id.sub continuous_const))).norm.measurable.comp S.measurable)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    [Nonempty A] [MeasurableSpace E] in
theorem normalize (u : Form E) (kill : ∀ x ∈ Vᗮ, u.2 x = 0) (nz : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ pool V := by
  have pos := norm_pos_iff.mpr nz
  refine ⟨?_,fun x hx => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']
  simp [kill x hx]

omit [FiniteDimensional ℝ E] [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    [Nonempty A] in
theorem signal_le_hit (S : Similarities A E) (o : E) {a : ℝ} (pa : 0 < a)
    (u : Form E) (nz : u ≠ 0) (x : Path A) :
    signal o (‖u‖⁻¹ • u) (S.Y x) ≤ a + Bridge.bit (hit S o u a) x := by
  by_cases hx : x ∈ hit S o u a
  · rw [Bridge.bit,indicator_of_mem hx]
    exact (signal_range _ _ _).2.trans (le_add_of_nonneg_left pa.le)
  rw [Bridge.bit,indicator_of_notMem hx,add_zero,signal]
  apply le_trans (min_le_left _ _)
  have pos := norm_pos_iff.mpr nz
  change ‖‖u‖⁻¹ • u.1 + ‖u‖⁻¹ • u.2 (S.Y x - o)‖ ≤ a
  rw [←smul_add,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,
    inv_mul_le_iff₀ pos,mul_comm]
  exact le_of_not_ge hx

omit [FiniteDimensional ℝ E] in
theorem chance {z : Stream A} {δ : ℝ} (pd : 0 < δ) (hz : z ∈ ready S p o δ)
    (u : Form E) (kill : ∀ x ∈ (S.carrier p).directionᗮ, u.2 x = 0) :
    min (δ/2) 1 ≤ (p.fresh z).real (hit S o u (δ/2)) := by
  by_cases nz : u = 0
  · have e : hit S o u (δ/2) = univ := by ext x; simp [hit,nz]
    rw [e,probReal_univ]
    exact min_le_right _ _
  let v := ‖u‖⁻¹ • u
  have h := hz v (normalize u kill nz)
  rw [conditional_mean] at h
  have it : Integrable (fun x => signal o v (S.Y x)) (p.fresh z) :=
    Bridge.Seam.bound_int ((signal_m o v).comp S.measurable)
      (fun _ => (signal_range _ _ _).1) (fun _ => (signal_range _ _ _).2)
  have i := Bridge.unit_int (μ := p.fresh z) (Bridge.bit_m (hit_m S o u (δ/2)))
    (Bridge.bit_abs _)
  have b := h.trans (integral_mono it ((integrable_const _).add i)
    (signal_le_hit S o (half_pos pd) u nz))
  simp only [Pi.add_apply] at b
  rw [integral_add (integrable_const _) i] at b
  simp [Bridge.bit,integral_indicator (hit_m S o u (δ/2)), Measure.real] at b ⊢
  left
  linarith only [b]

end Detect

end CutOverlaps.History.Junction
end

/-! On all but twice the lost mass, at least half of the row remains. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

theorem retain {X I : Type*} [MeasurableSpace X] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → I} (mf : Measurable f) {G : Set X} (mg : MeasurableSet G) :
    ∃ B : Set I, μ.real {x | f x ∉ B} ≤ 2 * μ.real Gᶜ ∧
      ∀ v ∈ B, 0 < μ.real {x | f x = v} ∧
        μ.real {x | f x = v} / 2 ≤ μ.real ({x | f x = v} ∩ G) := by
  let B := {v | 0 < μ.real {x | f x = v} ∧
    μ.real {x | f x = v} / 2 ≤ μ.real ({x | f x = v} ∩ G)}
  refine ⟨B,?_,fun v hv => hv⟩
  let C (v : ↥Bᶜ) := {x | f x = v.val}
  have mc (v) : MeasurableSet (C v) := mf (measurableSet_singleton _)
  have sep : Pairwise (fun v w => Disjoint (C v) (C w)) :=
    fun _ _ ne => Set.disjoint_left.mpr fun _ hx hy => ne (Subtype.ext (hx.symm.trans hy))
  have union : {x | f x ∉ B} = ⋃ v, C v := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨⟨f x,hx⟩,rfl⟩, fun hx => by
      obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      exact show f x ∉ B from (show f x = v.val from hv).symm ▸ v.property⟩
  have le (v) : μ.real (C v) ≤ μ.real (C v ∩ Gᶜ) * 2 := by
    by_cases pos : 0 < μ.real (C v)
    · have a : ¬ μ.real (C v) / 2 ≤ μ.real (C v ∩ G) :=
        fun e => v.property ⟨pos,e⟩
      have b := measureReal_inter_add_diff (μ := μ) (s := C v) mg
      rw [diff_eq] at b
      linarith only [a,b]
    exact (not_lt.mp pos).trans (by positivity)
  have s := hasSum_integral_iUnion mc sep
    (integrable_const (μ := μ) (1:ℝ)).integrableOn
  have t := hasSum_integral_iUnion mc sep
    ((integrable_const (μ := μ) (2:ℝ)).indicator mg.compl).integrableOn
  simp only [setIntegral_indicator mg.compl, setIntegral_const, smul_eq_mul, mul_one] at s t
  rw [union,mul_comm]
  exact (hasSum_le le s t).trans
    (mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right) (by norm_num))
end Detect

end CutOverlaps.History.Junction
end

/-! The last letters of a past record exactly the removed word. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

variable [MeasurableSpace E] [BorelSpace E]
    {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Law A} {S : Similarities A E}

def last (n : ℕ) (z : Stream A) : Word A n := fun i => z (n-1-i.val)

omit [MeasurableSingletonClass A] [Countable A] [Nonempty A] in
theorem last_m (n : ℕ) : Measurable (last (A := A) n) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] [Nonempty A] in
theorem record (n : ℕ) (x : Path A) :
    last n (past (shift n x)) = block 0 n x := by
  funext i
  simp only [last,past,CommonStates.Process.cut,shift,block,Nat.cast_zero]
  congr 1
  omega

omit [MeasurableSingletonClass A] [Countable A] [Nonempty A] in
theorem transfer (p : Law A) (n : ℕ) (B : Set (Word A n)) (m : MeasurableSet B) :
    p.μ.real {x | block 0 n x ∈ B} = p.pasts.real {z | last n z ∈ B} := by
  let f := past ∘ shift (n:ℤ) (A := A)
  have h : MeasurePreserving f p.μ p.pasts :=
    (show MeasurePreserving past p.μ p.pasts from ⟨past_m,rfl⟩).comp (p.moves n)
  have a := h.measureReal_preimage ((last_m n) m).nullMeasurableSet
  simpa only [f,Set.preimage_preimage,Set.preimage_setOf_eq,Set.preimage,
    Function.comp_apply,mem_setOf_eq,record] using a

omit [FiniteDimensional ℝ E] [Countable A] [Nonempty A] in
theorem across (p : Law A) {n : ℕ} (v : Word A n) (S : Similarities A E)
    (u : Form E) (o : E) (a : ℝ) :
    Bridge.mass p v * Bridge.outside p v (hit S o u a) =
    p.μ.real (past ⁻¹' {z | last n z = v} ∩ hit S o u a) := by
  have m : MeasurableSet {z | last n z = v} := (last_m n) (measurableSet_singleton v)
  rw [Bridge.mass_mul_outside,←(p.moves n).measureReal_preimage
    (((past_m m).inter
      (hit_m S o u a)).nullMeasurableSet)]
  congr 1
  ext x
  have h : S.Y (Bridge.exterior n x) = S.Y (shift n x) :=
    S.causal _ _ (by funext i; simp [Bridge.exterior,splice])
  simp only [mem_inter_iff,mem_preimage,mem_setOf_eq,record,hit,h]
end Detect

end CutOverlaps.History.Junction
end

/-! Integrating a conditional test only on admissible pasts. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

variable [MeasurableSpace E] [BorelSpace E]
    {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Law A} {S : Similarities A E}

theorem through (p : Law A) {T G : Set (Stream A)} (mt : MeasurableSet T)
    (mg : MeasurableSet G) {H : Set (Path A)} (mh : MeasurableSet H)
    {a : ℝ} (h : ∀ z ∈ G, a ≤ (p.fresh z).real H) :
    p.pasts.real (T ∩ G) * a ≤ p.μ.real (past ⁻¹' T ∩ H) := by
  let C := past ⁻¹' T ∩ H
  have mc : MeasurableSet C := (past_m mt).inter mh
  obtain ⟨_,i,e⟩ := Report.kernel_mean p.regroup
    ((integrable_const (1:ℝ)).indicator mc)
  have q : (∫ z, (T ∩ G).indicator (fun _ => a) z ∂p.pasts) ≤
      ∫ x, Bridge.bit C x ∂p.μ := by
    rw [Bridge.bit,←e]
    apply integral_mono_ae ((integrable_const _).indicator (mt.inter mg)) i
    letI := upgradeStandardBorel (Stream A)
    filter_upwards [Slice.realized (μ := p.μ) past_m] with z hz
    by_cases b : z ∈ T ∩ G
    · rw [indicator_of_mem b]
      apply (h z b.2).trans
      have r : ∫ x, C.indicator (fun _ => (1:ℝ)) x ∂p.fresh z =
          ∫ x, H.indicator (fun _ => (1:ℝ)) x ∂p.fresh z := by
        apply integral_congr_ae
        filter_upwards [hz] with x hx
        simp [C,hx,b.1,Set.indicator]
      rw [r]
      simp [integral_indicator mh]
    rw [indicator_of_notMem b]
    exact integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  simpa [Bridge.bit,integral_indicator (mt.inter mg),integral_indicator mc,
    smul_eq_mul,C] using q
end Detect

end CutOverlaps.History.Junction
end

/-! A uniform exterior test for every affine displacement, simultaneously over words of any chosen length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

open Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {o : E}

variable [MeasurableSpace E] [BorelSpace E]
    {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Law A} {S : Similarities A E}

theorem IntegrableWords.probes (d : IntegrableWords p S) (_po : o ∈ S.carrier p)
    {ζ : ℝ} (pz : 0 < ζ) :
    ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ n, ∃ B : Set (Word A n),
      p.μ.real {x | block 0 n x ∉ B} ≤ ζ ∧
      ∀ v ∈ B, ∀ (b : E) (L : E →L[ℝ] E),
        (∀ x ∈ (S.carrier p).directionᗮ, L x = 0) →
          a ≤ Bridge.outside p v {x | 2*c*max ‖b‖ ‖L‖ ≤ ‖b + L (S.Y x-o)‖} := by
  obtain ⟨δ,pd,small⟩ := enough_pasts d o (half_pos pz)
  let a := min (δ/2) 1
  have pa : 0 < a := lt_min (half_pos pd) zero_lt_one
  refine ⟨δ/4,a/2,by positivity,half_pos pa,fun n => ?_⟩
  have m := ready_m S p o δ
  obtain ⟨B,bad,good⟩ := retain (μ := p.pasts) (last_m n) m
  refine ⟨B,?_,fun v hv b L kill => ?_⟩
  · have h := transfer p n Bᶜ (Set.to_countable _).measurableSet
    exact h.le.trans (bad.trans (by linarith only [small]))
  let u : Form E := (b,L)
  have e : Bridge.mass p v = p.pasts.real {z | last n z = v} :=
    transfer p n {v} (measurableSet_singleton v)
  have mt : MeasurableSet {z | last n z = v} := last_m n (measurableSet_singleton v)
  have h := through p mt m (hit_m S o u (δ/2)) (fun _ hz => chance pd hz u kill)
  obtain ⟨pos,t⟩ := good v hv
  rw [show 2*(δ/4) = δ/2 by ring]
  change a/2 ≤ Bridge.outside p v (hit S o u (δ/2))
  apply le_of_mul_le_mul_left _ (show 0 < Bridge.mass p v by rwa [e])
  rw [across,e,show p.pasts.real {z | last n z = v} * (a/2) =
    p.pasts.real {z | last n z = v} / 2 * a by ring]
  exact (mul_le_mul_of_nonneg_right t pa.le).trans h

end CutOverlaps.History.Junction
end
