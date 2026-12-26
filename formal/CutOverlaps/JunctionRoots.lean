import CutOverlaps.JunctionOrthogonal

/-! No proper nonzero subspace is invariant under the special orthogonal group. The operator group is infinite as soon as a coordinate pair exists. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {e f : E} [FiniteDimensional ℝ E]

theorem two_mirrors {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    orient (mirror u * mirror v) = 1 := by
  rw [map_mul,orientation hu,orientation hv]
  norm_num

omit [FiniteDimensional ℝ E] in
theorem Axes.rotate (a : Axes e f) (x : ℝ) :
    (mirror (arc e f (x/2)) * mirror e) e = arc e f x := by
  have h := a.arc_flip (x/2) 0
  rw [arc_zero,show 2*(x/2)-0 = x by ring] at h
  rw [apply_mul,show mirror e e = -e from reflection_orthogonalComplement_singleton_eq_neg _,
    map_neg,h,neg_neg]

theorem special_infinite (a : Axes e f) : (special E).Infinite := by
  let q := fun g : E →L[ℝ] E => ⟪g e,e⟫
  have sub : Set.Icc (-1:ℝ) 1 ⊆ q '' special E := by
    intro t ht
    let x := Real.arccos t
    have ne := norm_ne_zero_iff.mp (by rw [a.first];norm_num : ‖e‖ ≠ 0)
    let g := mirror (arc e f (x/2)) * mirror e
    have det : orient g = 1 := two_mirrors (a.arc_ne _) ne
    rw [special_image]
    refine ⟨op g,⟨g,det,rfl⟩,?_⟩
    have h := a.arc_inner x 0
    rw [arc_zero,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero] at h
    exact (congrArg (fun v => ⟪v,e⟫) (a.rotate x)).trans
      (h.trans (Real.cos_arccos ht.1 ht.2))
  exact fun finite => (Set.Icc_infinite (by norm_num : (-1:ℝ)<1)) ((finite.image q).subset sub)

theorem irreducible (U : Submodule ℝ E)
    (h : ∀ g : O E, orient g = 1 → ∀ x ∈ U, g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases zero : U = ⊥
  · exact Or.inl zero
  right
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zero
  apply eq_top_iff.mpr
  intro y _
  by_cases hy : y = 0
  · rw [hy]
    exact U.zero_mem
  let u := (‖y‖/‖x‖) • x
  have hu : u ∈ U := U.smul_mem _ hx
  have length : ‖u‖ = ‖y‖ := by
    rw [show u = (‖y‖/‖x‖) • x from rfl,norm_smul,Real.norm_of_nonneg
      (div_nonneg (norm_nonneg _) (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nx)]
  have nu : u ≠ 0 := norm_ne_zero_iff.mp (length ▸ norm_ne_zero_iff.mpr hy)
  by_cases same : u = y
  · rwa [←same]
  have g := h _ (two_mirrors (sub_ne_zero.mpr same) nu) _ hu
  rw [apply_mul,show mirror u u = -u from reflection_orthogonalComplement_singleton_eq_neg _,
    map_neg,show mirror (u-y) u = y from reflection_sub length] at g
  exact U.neg_mem_iff.mp g

end Rotations

end CutOverlaps.History.Tail
end

/-! A square-integrable remainder contributes a uniformly controlled centred profile, and a vanishing uncentred tail at infinity. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}

theorem measure_tail (mf : Measurable f) :
    Tendsto (fun t => μ.real {x | t < f x}) atTop (𝓝 0) := by
  let U (t : ℝ) := {x | t < f x}
  have ma (t) : MeasurableSet (U t) := measurableSet_lt measurable_const mf
  have anti : Antitone U := fun _ _ h _ hx => lt_of_le_of_lt h hx
  have empty : (⋂ t, U t) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    exact fun x hx => lt_irrefl (f x) (mem_iInter.mp hx (f x))
  have v := tendsto_measure_iInter_atTop (fun t => (ma t).nullMeasurableSet) anti
    ⟨0,measure_ne_top μ _⟩
  rw [empty,measure_empty] at v
  simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal
    (by simp : (0:ℝ≥0∞) ≠ ∞)).comp v

def square (μ : Measure X) (f : X → ℝ) := ∫⁻ x, squareCost (f x) ∂μ

theorem markov (mf : Measurable f) (fin : square μ f ≠ ∞)
    {t : ℝ} (ht : 0 ≤ t) :
    profile μ f t ≤ (μ.withDensity (fun x => squareCost (f x))).real {x | t < f x} := by
  haveI := isFiniteMeasure_withDensity (show ∫⁻ x, squareCost (f x) ∂μ ≠ ∞ from fin)
  have h : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const mf
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [withDensity_apply _ h,profile,ENNReal.ofReal_mul (sq_nonneg _),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),←Measure.restrict_apply_univ,←lintegral_const]
  exact setLIntegral_mono' h (fun x hx => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht hx.le _))

theorem profile_le (mf : Measurable f) (fin : square μ f ≠ ∞) {t : ℝ} (ht : 0 ≤ t) :
    profile μ f t ≤ (square μ f).toReal := by
  haveI := isFiniteMeasure_withDensity (show ∫⁻ x, squareCost (f x) ∂μ ≠ ∞ from fin)
  refine (markov μ mf fin ht).trans ?_
  have b := measureReal_mono (μ := μ.withDensity (fun x => squareCost (f x)))
    (subset_univ {x | t < f x})
  rw [measureReal_def,measureReal_def,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at b
  exact b

theorem profile_zero (mf : Measurable f) (fin : square μ f ≠ ∞) :
    Tendsto (profile μ f) atTop (𝓝 0) := by
  haveI := isFiniteMeasure_withDensity (show ∫⁻ x, squareCost (f x) ∂μ ≠ ∞ from fin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (measure_tail (μ.withDensity (fun x => squareCost (f x))) mf)
    (Eventually.of_forall (profile_nn _ _)) ((eventually_ge_atTop 0).mono
      fun _ ht => markov μ mf fin ht)

theorem profile_shift (mf : Measurable f) (fin : square μ (centered f) ≠ ∞) :
    Tendsto (profile μ f) atTop (𝓝 0) := by
  have mc : Measurable (centered f) := continuous_abs.measurable.comp (mf.sub measurable_const)
  have v := ((profile_zero μ mc fin).comp
    ((tendsto_id (α := ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul 4
  rw [mul_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (Eventually.of_forall (profile_nn _ _)) ?_
  filter_upwards [eventually_ge_atTop 2] with t ht
  have sub : {x | t < f x} ⊆ {x | t/2 < centered f x} := by
    intro x (hx : t < f x)
    exact lt_of_lt_of_le (by linarith only [hx,ht] : t/2 < f x - 1) (le_abs_self _)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) sub) (sq_nonneg t)).trans_eq ?_
  change _ = 4 * ((t/2)^2 * μ.real {x | t/2 < centered f x})
  ring

end CutOverlaps.History.Tail
end

/-! A quantitative form of the root estimate. It requires only the joint reference error and the missing state mass. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Tile
variable (d : Tile X Y)

theorem toll_bound (p : ℝ) :
    ∫⁻ z, d.toll p z ∂d.base ≤ 144*d.error + 4*squareCost (1-p) := by
  have v : Measurable (fun z : X × Y => d.vx z.1) := d.vx_m.comp measurable_fst
  have w : Measurable (fun z : X × Y => d.row z.1 * d.vy z.2) :=
    (d.row_m.comp measurable_fst).mul (d.vy_m.comp measurable_snd)
  have l : ∫⁻ z, d.vx z.1 ∂d.base ≤ d.error := by
    have e : d.base.map Prod.fst = d.left := Measure.fst_prod
    rw [←lintegral_map d.vx_m measurable_fst,e]
    exact d.row_error
  have r : ∫⁻ z, d.row z.1 * d.vy z.2 ∂d.base ≤ d.error := by
    rw [lintegral_prod_mul d.row_m.aemeasurable d.vy_m.aemeasurable,d.row_total,one_mul]
    exact d.col_error
  have v' : Measurable (fun z : X × Y => 64 * d.vx z.1) := measurable_const.mul v
  have w' : Measurable (fun z : X × Y => 16 * (d.row z.1 * d.vy z.2)) := measurable_const.mul w
  have e' : Measurable (fun z => 4 * squareCost (1-p) * d.independent z) :=
    measurable_const.mul d.independent_m
  unfold toll
  rw [lintegral_add_right _ e',lintegral_add_right _ w',lintegral_add_right _ v',
    lintegral_const_mul _ d.cost_mk,lintegral_const_mul _ v,lintegral_const_mul _ w,
    lintegral_const_mul _ d.independent_m,d.independent_total,mul_one]
  refine add_le_add_left ?_ _
  calc
    _ ≤ 64*d.error + 64*d.error + 16*d.error :=
      add_le_add (add_le_add le_rfl (mul_le_mul_right l 64)) (mul_le_mul_right r 16)
    _ = 144*d.error := by ring

end Tile

variable [MeasurableSpace S]

namespace Mixture
variable (m : Mixture X Y S)
variable [MeasurableSingletonClass S]
variable [Countable S]

theorem root (s : S) :
    ∫⁻ z in m.rect s, squareCost (m.h z - 1) ∂m.q ≤
      144*(m.tile s).error + 4*squareCost (1 - m.π s) := by
  have h := m.shifted s MeasurableSet.univ 1
  rw [univ_inter,Measure.restrict_univ] at h
  simp only [one_mul] at h
  rw [h]
  exact (lintegral_mono_ae ((m.tile s).toll_point (m.π s))).trans
    ((m.tile s).toll_bound (m.π s))

end Mixture

end CutOverlaps.History.Tail
end

/-! A concrete finite symmetric alphabet generating a dense subgroup of SO(E). For each plane through the first basis vector take the two indicated rotations and their inverses. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Module Submodule
open scoped RealInnerProductSpace
namespace Rotations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inv_orient {g : O E} (h : orient g = 1) : orient g⁻¹ = 1 := by
  have e := congrArg orient (mul_inv_cancel g)
  rw [map_one,map_mul,h,one_mul] at e
  exact e

variable {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ E) (i : ι)

def delta (u : Bool) : ℝ := if u then √2/2 else 1/2

def sweep (p : {j // i ≠ j} × Bool) :=
  mirror (arc (B i) (B p.1) (delta p.2)) * mirror (B i)

def moves := insert 1 (range (sweep B i) ∪ Inv.inv '' range (sweep B i))

theorem moves_finite : (moves B i).Finite :=
  ((finite_range _).union ((finite_range _).image _)).insert _

theorem moves_one : 1 ∈ moves B i := mem_insert _ _

theorem moves_inv {g : O E} (h : g ∈ moves B i) : g⁻¹ ∈ moves B i := by
  rcases h with eq | yes | ⟨v,hv,eq⟩
  · rw [eq,inv_one]
    exact moves_one _ _
  · exact Or.inr (Or.inr ⟨g,yes,rfl⟩)
  rw [←eq,inv_inv]
  exact Or.inr (Or.inl hv)

variable [FiniteDimensional ℝ E]

theorem sweep_det (p : {j // i ≠ j} × Bool) : orient (sweep B i p) = 1 :=
  two_mirrors ((axes B i p.1.property).arc_ne _) (B.orthonormal.ne_zero _)

theorem moves_det {g : O E} (h : g ∈ moves B i) : orient g = 1 := by
  rcases h with rfl | ⟨p,rfl⟩ | ⟨_,⟨p,rfl⟩,rfl⟩
  · exact map_one _
  · exact sweep_det _ _ _
  exact inv_orient (sweep_det _ _ _)

theorem generated_det (g : O E) (h : g ∈ Subgroup.closure (moves B i)) :
    orient g = 1 := by
  induction h using Subgroup.closure_induction with
  | mem _ hu => exact moves_det _ _ hu
  | one => exact map_one _
  | mul _ _ _ _ h k => rw [map_mul,h,k,one_mul]
  | inv _ _ h => exact inv_orient h

theorem generated : closure (op '' (Subgroup.closure (moves B i) : Set (O E))) = special E := by
  apply closure_eq (e := B i) (generated_det B i)
  apply every_normal B i
  intro j ij x y ne
  have both (a : Bool) : normal (Subgroup.closure (moves B i)) (B i) (arc (B i) (B j) (delta a)) :=
    Subgroup.subset_closure (show sweep B i (⟨j,ij⟩,a) ∈ moves B i from
      Or.inr (Or.inl (mem_range_self _)))
  exact (axes B i ij).plane (both true) (both false) x y ne

theorem generated_infinite {j : ι} (ne : i ≠ j) :
    (↑(Subgroup.closure (moves B i)) : Set (O E)).Infinite := by
  intro fin
  have e := generated B i
  rw [(fin.image op).isClosed.closure_eq] at e
  exact special_infinite (axes B i ne) (e ▸ fin.image op)

end Rotations

end CutOverlaps.History.Tail
end

/-! Reading the first peak high enough to contribute. No monotonicity of the heights or independence of the exceptional events is needed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Peaks (μ : Measure X) (f : X → ℝ) where
  event : ℕ → Set X
  known : ∀ n, MeasurableSet (event n)
  height : ℕ → ℝ
  high : ∀ t, ∃ n, t ≤ height n
  range_on : ∀ n, ∀ᵐ x ∂μ.restrict (event n), 1 ≤ f x ∧ f x ≤ height n
  size : ℕ → ℝ
  price : ℕ → ℝ
  local_bound : ∀ n t, 0 < t → t^2 * μ.real ({x | t < f x} ∩ event n) ≤ size n
  after : ∀ n, height n ^ 2 * μ.real (⋃ k : ℕ, event (n + 1 + k)) ≤ price n

namespace Peaks
variable {μ : Measure X} {f : X → ℝ} (P : Peaks μ f)

def first (t : ℝ) := Nat.find (P.high t)
def rest := (⋃ n, P.event n)ᶜ
def outer (n : ℕ) := ⋃ k : ℕ, P.event (n + 1 + k)

theorem rest_m : MeasurableSet P.rest := (MeasurableSet.iUnion P.known).compl

theorem reached (t : ℝ) : t ≤ P.height (P.first t) := Nat.find_spec (P.high t)

theorem first_top : Tendsto P.first atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  obtain ⟨b,hb⟩ := ((finite_Iio n).image P.height).bddAbove
  filter_upwards [eventually_gt_atTop b] with t ht
  exact le_of_not_gt fun h => ht.not_ge ((P.reached t).trans (hb ⟨P.first t,h,rfl⟩))

theorem all_range :
    ∀ᵐ x ∂μ, ∀ n, x ∈ P.event n → 1 ≤ f x ∧ f x ≤ P.height n :=
  ae_all_iff.mpr fun n => (ae_restrict_iff' (P.known n)).mp (P.range_on n)

theorem split (g : X → ℝ) (dom : ∀ x, 1 ≤ f x → g x ≤ f x) (t : ℝ) :
    {x | t < g x} ≤ᵐ[μ] ((({x | t < f x} ∩ P.event (P.first t)) ∪ P.outer (P.first t)) ∪
       ({x | t < g x} ∩ P.rest) : Set X) := by
  filter_upwards [P.all_range] with x hx
  intro (h : t < g x)
  by_cases hrest : x ∈ P.rest
  · exact Or.inr ⟨h,hrest⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (not_not.mp hrest)
  have hi := hx n hn
  have ht := h.trans_le (dom x hi.1)
  left
  rcases lt_trichotomy n (P.first t) with lt | eq | gt
  · exact (Nat.find_min (P.high t) lt (ht.le.trans hi.2)).elim
  · exact Or.inl ⟨ht,eq ▸ hn⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le gt
    exact Or.inr (mem_iUnion.mpr ⟨k,hk ▸ hn⟩)

variable [IsFiniteMeasure μ]

theorem estimate (g : X → ℝ) (dom : ∀ x, 1 ≤ f x → g x ≤ f x)
    {t : ℝ} (ht : 0 < t) :
    profile μ g t ≤ P.size (P.first t) + P.price (P.first t) +
      profile (μ.restrict P.rest) g t := by
  have sub := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (P.split g dom t))
  change μ.real _ ≤ μ.real _ at sub
  have b := sub.trans ((measureReal_union_le _ _).trans (add_le_add_left
    (measureReal_union_le _ _) _))
  rw [profile,profile,measureReal_restrict_apply' P.rest_m]
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg t)).trans ?_
  rw [mul_add,mul_add]
  refine add_le_add_left (add_le_add (P.local_bound _ _ ht) ?_) _
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (P.reached t) 2)
    measureReal_nonneg).trans (P.after _)

end Peaks

end CutOverlaps.History.Tail
end

/-! The limsup and the centred weak norm depend only on the separated peak charges and the off-peak square error. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Peaks
variable {μ : Measure X} {f : X → ℝ} (P : Peaks μ f)

def charge (j : ℕ) := P.size j + P.price j
def error := square (μ.restrict P.rest) (centered f)

variable [IsFiniteMeasure μ]
theorem weak_estimate (mf : Measurable f) (fin : P.error ≠ ∞)
    {C : ℝ} (hC : ∀ j, P.charge j ≤ C) :
    BddAbove (values μ (centered f)) ∧ weak μ (centered f) ≤ C + P.error.toReal := by
  have hi : C + P.error.toReal ∈ upperBounds (values μ (centered f)) := by
    rintro _ ⟨t,ht,rfl⟩
    have dom : ∀ x, 1 ≤ f x → centered f x ≤ f x := by
      intro x hx
      rw [centered,abs_of_nonneg (sub_nonneg.mpr hx)]
      exact sub_le_self _ zero_le_one
    have mc : Measurable (centered f) := continuous_abs.measurable.comp (mf.sub measurable_const)
    exact (P.estimate (centered f) dom ht).trans (add_le_add (hC _) (profile_le _ mc fin
      (mem_Ioi.mp ht).le))
  exact ⟨⟨_,hi⟩,csSup_le (values_nonempty _ _) hi⟩

theorem limsup_estimate (mf : Measurable f) (fin : P.error ≠ ∞)
    {C : ℝ} (hC : Tendsto P.charge atTop (𝓝 C)) :
    IsBoundedUnder (· ≤ ·) atTop (profile μ f) ∧ limsup (profile μ f) atTop ≤ C := by
  let b (t : ℝ) := P.charge (P.first t) + profile (μ.restrict P.rest) f t
  have tb : Tendsto b atTop (𝓝 C) := by
    simpa only [add_zero] using (hC.comp P.first_top).add (profile_shift _ mf fin)
  have le : profile μ f ≤ᶠ[atTop] b := (eventually_gt_atTop 0).mono fun _ ht =>
    P.estimate f (fun _ _ => le_rfl) ht
  have lo := isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (profile_nn μ f))
  refine ⟨?_,(limsup_le_limsup le lo tb.isBoundedUnder_le).trans_eq tb.limsup_eq⟩
  exact isBoundedUnder_of_eventually_le (le.trans (tb.eventually
    (ge_mem_nhds (lt_add_one C))))

end Peaks

namespace Mixture
variable (m : Mixture X Y ℕ) (P : Peaks m.q m.h)

theorem exact_quarter (fin : P.error ≠ ∞) (lim : Tendsto P.charge atTop (𝓝 (1/4))) :
    IsBoundedUnder (· ≤ ·) atTop (profile m.q m.h) ∧
    limsup (profile m.q m.h) atTop = 1/4 := by
  obtain ⟨h,upper⟩ := P.limsup_estimate m.h_m fin lim
  exact ⟨h,le_antisymm upper (m.quarter h)⟩

theorem weak_sandwich (fin : P.error ≠ ∞) {C : ℝ} (hC : ∀ j, P.charge j ≤ C) :
    BddAbove (values m.q (centered m.h)) ∧
    1/4 ≤ weak m.q (centered m.h) ∧ weak m.q (centered m.h) ≤ C + P.error.toReal := by
  obtain ⟨h,upper⟩ := P.weak_estimate m.h_m fin hC
  exact ⟨h,m.quarter_centered h,upper⟩

end Mixture

end CutOverlaps.History.Tail
end

/-! A countable family of central reference events. Positive states are indexed by n+1, the missing state 0 being the root. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem cost_mul (x y : ℝ) : squareCost (x*y) = squareCost x * squareCost y := by
  rw [squareCost,squareCost,squareCost,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]

namespace Mixture
variable (m : Mixture X Y ℕ)

theorem small : Tendsto (fun n => m.π (n+1)) atTop (𝓝 0) := by
  have h : ∑' n, m.weight n ≠ ∞ := by rw [show ∑' n, m.weight n = 1 from m.total]; simp
  have lim := (ENNReal.summable_toReal h).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,m.mass_eq] using lim

theorem upper_peaks (c : ∀ n, Center (m.tile (n+1))) (n : ℕ)
    {H P : ℝ} (hp : 0 ≤ P)
    (hs : ∑' k : ℕ, squareCost (H * m.π (n+1+k+1)) ≤ ENNReal.ofReal P) :
    H^2 * m.q.real (⋃ k : ℕ, m.peak (c (n+1+k))) ≤ P := by
  apply (ENNReal.ofReal_le_ofReal_iff hp).mp
  rw [ENNReal.ofReal_mul (sq_nonneg _),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (mul_le_mul_right (measure_iUnion_le _) _).trans ?_
  rw [←ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum (fun k => ?_)).trans hs
  rw [cost_mul]
  apply mul_le_mul_right
  have b := measure_mono (μ := m.q) (show m.peak (c (n+1+k)) ⊆ m.rect _ from inter_subset_right)
  rw [m.product_mass] at b
  simpa only [squareCost,ENNReal.ofReal_pow (m.positive _).le] using b

end Mixture

structure Levels (m : Mixture X Y ℕ) where
  c : ∀ n, Center (m.tile (n+1))
  cap : ℕ → ℝ
  large : ∀ n, 1 ≤ cap n
  mass : ∀ n, m.π (n+1) ≤ 1/4
  bound : ∀ n, ∀ᵐ z ∂(m.tile (n+1)).base.restrict (c n).event,
    (m.tile (n+1)).k z ≤ cap n
  size : ℕ → ℝ
  input : ∀ n t, 0 < t → t^2 * (m.tile (n+1)).base.real
    ({z | t < (m.tile (n+1)).k z} ∩ (c n).event) ≤ size n
  price : ℕ → ℝ
  pay : ∀ n, 0 ≤ price n
  sparse : ∀ n, ∑' k : ℕ, squareCost (cap n / m.π (n+1) * m.π (n+1+k+1)) ≤
    ENNReal.ofReal (price n)

variable {m : Mixture X Y ℕ}
namespace Levels
variable (r : Levels m)

def height (n : ℕ) := r.cap n / m.π (n+1)

theorem high (t : ℝ) : ∃ n, t ≤ r.height n := by
  have h := m.small.const_mul t
  rw [mul_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (ge_mem_nhds zero_lt_one)).exists
  exact ⟨n,(le_div_iff₀ (m.positive _)).mpr (hn.trans (r.large n))⟩

theorem range_on (n : ℕ) : ∀ᵐ z ∂m.q.restrict (m.peak (r.c n)),
    1 ≤ m.h z ∧ m.h z ≤ r.height n := by
  rw [m.q_peak,Measure.ae_ennreal_smul_measure_iff (pow_ne_zero _ (m.live _))]
  filter_upwards [ae_restrict_of_ae (m.tile (n+1)).k_floor,r.bound n,
    m.central_formula (r.c n)] with z floor upper eq
  rw [eq,height]
  exact ⟨(one_le_div (m.positive _)).mpr ((r.mass n).trans floor),
    div_le_div_of_nonneg_right upper (m.positive _).le⟩

theorem one_level (n : ℕ) (t : ℝ) (ht : 0 < t) :
    t^2 * m.q.real ({z | t < m.h z} ∩ m.peak (r.c n)) ≤ r.size n := by
  rw [m.central_tail,←mul_assoc,←mul_pow]
  exact r.input n _ (mul_pos ht (m.positive _))

def peaks : Peaks m.q m.h where
  event n := m.peak (r.c n)
  known n := m.peak_m (r.c n)
  height := r.height
  high := r.high
  range_on := r.range_on
  size := r.size
  price := r.price
  local_bound := r.one_level
  after n := m.upper_peaks r.c n (r.pay n) (r.sparse n)

end Levels

end CutOverlaps.History.Tail
end

/-! All off-centre errors are charged either to the missing root-square mass, to the root conditional error, or to the off-centre second moment of the reference kernels. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] in
theorem centered_cost (f : X → ℝ) (x : X) :
    squareCost (centered f x) = squareCost (f x - 1) := by
  simp only [squareCost,centered,sq_abs]

namespace Mixture
variable (m : Mixture X Y ℕ)

theorem mismatch_m : MeasurableSet m.mismatch :=
  (measurableSet_eq_fun (m.mL.comp measurable_fst) (m.mR.comp measurable_snd)).compl

theorem mismatch_zero : ∫⁻ z in m.mismatch, squareCost (m.h z) ∂m.q = 0 := by
  rw [←lintegral_zero (μ := m.q.restrict m.mismatch)]
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_iff' m.mismatch_m).mpr m.off] with z hz
  rw [hz,cost_zero]

theorem nonroot_shift (D : Set (X × Y)) (inside : D ⊆ (m.rect 0)ᶜ) :
    ∫⁻ z in D, squareCost (centered m.h z) ∂m.q ≤
      (1 - m.weight 0 ^ 2) + ∫⁻ z in D, squareCost (m.h z) ∂m.q := by
  have hi (z : X × Y) : squareCost (centered m.h z) ≤ 1 + squareCost (m.h z) := by
    rw [centered_cost,←cost_one,squareCost,squareCost,squareCost,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [m.h_nonneg z])
  refine (lintegral_mono hi).trans ?_
  rw [lintegral_add_left measurable_const,setLIntegral_const,one_mul]
  have h := measure_mono (μ := m.q) inside
  rw [measure_compl (m.rect_m _) (measure_ne_top _ _),measure_univ,m.product_mass] at h
  exact add_le_add_left h _

end Mixture

variable {m : Mixture X Y ℕ}
namespace Levels
variable (r : Levels m)

def spent (n : ℕ) := ∫⁻ z in (r.c n).eventᶜ,
  squareCost ((m.tile (n+1)).k z) ∂(m.tile (n+1)).base

def nonroot := r.peaks.rest ∩ (m.rect 0)ᶜ

theorem nonroot_m : MeasurableSet r.nonroot := r.peaks.rest_m.inter (m.rect_m 0).compl

theorem cover :
    r.nonroot ⊆ m.mismatch ∪ ⋃ n, (r.c n).eventᶜ ∩ m.rect (n+1) := by
  intro z hz
  by_cases neq : m.L z.1 ≠ m.R z.2
  · exact Or.inl neq
  have in_rect : z ∈ m.rect (m.L z.1) := ⟨rfl,(not_not.mp neq).symm⟩
  right
  cases e : m.L z.1 with
  | zero => exact (hz.2 (e ▸ in_rect)).elim
  | succ n =>
    rw [e] at in_rect
    refine mem_iUnion.mpr ⟨n,?_,in_rect⟩
    exact fun h => hz.1 (mem_iUnion.mpr ⟨n,h,in_rect⟩)

theorem nonroot_cost :
    ∫⁻ z in r.nonroot, squareCost (m.h z) ∂m.q ≤ 16 * ∑' n, r.spent n := by
  refine (lintegral_mono_set r.cover).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [m.mismatch_zero,zero_add,←ENNReal.tsum_mul_left]
  exact (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun n =>
    m.second_bound (n+1) (r.c n).known.compl)

def budget := 144 * (m.tile 0).error + 4 * squareCost (1-m.π 0) +
  ((1 - m.weight 0 ^ 2) + 16 * ∑' n, r.spent n)

theorem off_peak : r.peaks.error ≤ r.budget := by
  have inc : r.peaks.rest ⊆ m.rect 0 ∪ r.nonroot := by
    intro z hz
    by_cases hr : z ∈ m.rect 0
    · exact Or.inl hr
    exact Or.inr ⟨hz,hr⟩
  refine (lintegral_mono_set (f := fun z => squareCost (centered m.h z)) (μ := m.q)
    inc).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · simp only [centered_cost]
    exact m.root 0
  · exact (m.nonroot_shift _ inter_subset_right).trans (add_le_add_right r.nonroot_cost _)

end Levels

end CutOverlaps.History.Tail
end

/-! A common integral estimate for subquadratic moments and for the Luxemburg modular at every positive scale. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def average (μ : Measure X) (f : X → ℝ) (ψ : ℝ → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (ψ (centered f x)) ∂μ

def Gentle (ψ : ℝ → ℝ) := ∀ ε > 0, ∃ C ≥ 0, ∀ x ≥ 0, ψ x ≤ ε + C*x^2

variable {m : Mixture X Y ℕ}
namespace Levels
variable (r : Levels m)

def tariff (ψ : ℝ → ℝ) := ∑' j, squareCost (m.π (j+1)) * ENNReal.ofReal (ψ (r.height j))

theorem fee (ψ : ℝ → ℝ) (mono : MonotoneOn ψ (Ici 0)) (j : ℕ) :
    ∫⁻ z in r.peaks.event j, ENNReal.ofReal (ψ (centered m.h z)) ∂m.q ≤
      squareCost (m.π (j+1)) * ENNReal.ofReal (ψ (r.height j)) := by
  have b : ∀ᵐ z ∂m.q.restrict (r.peaks.event j), ENNReal.ofReal (ψ (centered m.h z)) ≤
      ENNReal.ofReal (ψ (r.height j)) := by
    filter_upwards [r.range_on j] with z hz
    have e : centered m.h z ≤ r.height j := by
      rw [centered,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      exact (sub_le_self _ zero_le_one).trans hz.2
    exact ENNReal.ofReal_le_ofReal (mono (mem_Ici.mpr (abs_nonneg (m.h z - 1)))
      (mem_Ici.mpr ((abs_nonneg (m.h z - 1)).trans e)) e)
  refine (lintegral_mono_ae b).trans ?_
  rw [setLIntegral_const,mul_comm]
  apply mul_le_mul_left
  have h := m.peak_mass (r.c j)
  rw [measureReal_def] at h
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal h

theorem gauge (ψ : ℝ → ℝ) (mono : MonotoneOn ψ (Ici 0))
    {ε C : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ C) (hg : ∀ x ≥ 0, ψ x ≤ ε + C*x^2) :
    average m.q m.h ψ ≤
      r.tariff ψ + (ENNReal.ofReal ε + ENNReal.ofReal C * r.peaks.error) := by
  let F z := ENNReal.ofReal (ψ (centered m.h z))
  have sub : univ ⊆ (⋃ n, r.peaks.event n) ∪ r.peaks.rest := by
    rw [Peaks.rest,union_compl_self]
  change ∫⁻ z, F z ∂m.q ≤ _
  conv_lhs => rw [←Measure.restrict_univ (μ := m.q)]
  refine (lintegral_mono_set sub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum (r.fee ψ mono))) ?_))
  have b (z) : F z ≤ ENNReal.ofReal ε + ENNReal.ofReal C * squareCost (centered m.h z) := by
    simpa only [ENNReal.ofReal_add he (mul_nonneg hc (sq_nonneg _)),
      ENNReal.ofReal_mul hc] using ENNReal.ofReal_le_ofReal (hg (centered m.h z) (abs_nonneg _))
  refine (lintegral_mono b).trans ?_
  have mc : Measurable (centered m.h) := continuous_abs.measurable.comp (m.h_m.sub measurable_const)
  rw [lintegral_add_left measurable_const,setLIntegral_const,lintegral_const_mul _
    (show Measurable (fun z => squareCost (centered m.h z)) from cost_m.comp mc)]
  exact add_le_add_left (mul_le_of_le_one_right' prob_le_one) _

end Levels

end CutOverlaps.History.Tail
end

/-! Pass from separated level charges to a sequence of actual weak moments and integral estimates. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Levels

variable {m : ℕ → Mixture X Y ℕ} (r : ∀ n, Levels (m n))

theorem error_zero (budget_zero : Tendsto (fun n => (r n).budget) atTop (𝓝 0)) :
    Tendsto (fun n => (r n).peaks.error) atTop (𝓝 0) :=
  tendsto_nhds_bot_mono' budget_zero (fun n => (r n).off_peak)

theorem weak_zero (low : Tendsto (fun n => (r n).budget) atTop (𝓝 0))
    {C : ℕ → ℝ} (limit : Tendsto C atTop (𝓝 (1/4)))
    (upper : ∀ n j, (r n).peaks.charge j ≤ C n) :
    Tendsto (fun n => weak (m n).q (centered (m n).h)) atTop (𝓝 (1/4)) := by
  have v := error_zero r low
  have real := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp v
  rw [ENNReal.toReal_zero] at real
  have high := limit.add real
  rw [add_zero] at high
  have sandwich := (v.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ∞))).mono
    (fun n hn => ((m n).weak_sandwich (r n).peaks hn.ne (upper n)).2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
    (sandwich.mono (fun _ h => h.1)) (sandwich.mono (fun _ h => h.2))

theorem average_zero (low : Tendsto (fun n => (r n).budget) atTop (𝓝 0))
    {ψ : ℝ → ℝ} (mono : MonotoneOn ψ (Ici 0)) (gentle : Gentle ψ)
    (fee_zero : Tendsto (fun n => (r n).tariff ψ) atTop (𝓝 0)) :
    Tendsto (fun n => average (m n).q (m n).h ψ) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases top : e = ∞
  · exact Eventually.of_forall (fun _ => le_top.trans_eq top.symm)
  obtain ⟨ε,pos,lt⟩ := exists_between he
  have fin := (lt.trans_le le_top).ne
  obtain ⟨C,hC,hg⟩ := gentle ε.toReal (ENNReal.toReal_pos pos.ne' fin)
  have t := fee_zero.add (tendsto_const_nhds (x := ENNReal.ofReal ε.toReal) |>.add
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (error_zero r low)
      (Or.inr ENNReal.ofReal_ne_top)))
  rw [mul_zero,add_zero,zero_add,ENNReal.ofReal_toReal fin] at t
  filter_upwards [t.eventually (ge_mem_nhds lt)] with n hn
  refine ((r n).gauge ψ mono ENNReal.toReal_nonneg hC hg).trans ?_
  rwa [ENNReal.ofReal_toReal fin]

end Levels

end CutOverlaps.History.Tail
end
