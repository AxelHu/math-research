import Escape.Stationary
import RowWalk.Transpose

/-! # No charged proper subspace and uniform small tubes -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Escape
open MeasureTheory FlagRecovery.Barrier RowWalk
open FlagRecovery.Barrier.Irreducible

section SphereLaw

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]

lemma compact_unit (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : CompactSpace (Sphere V) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  change CompactSpace {x : V // ‖x‖ = 1}
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0:V) 1

def adj (B : Action V) : Action V where
  toLinearMap := LinearMap.adjoint B.toLinearMap
  invFun := LinearMap.adjoint B.symm.toLinearMap
  left_inv x := by
    change LinearMap.adjoint B.symm.toLinearMap (LinearMap.adjoint B.toLinearMap x) = x
    rw [← LinearMap.comp_apply,← LinearMap.adjoint_comp]
    have h : B.toLinearMap.comp B.symm.toLinearMap = LinearMap.id := by
      ext y
      exact B.apply_symm_apply _
    rw [h,LinearMap.adjoint_id]
    rfl
  right_inv x := by
    change LinearMap.adjoint B.toLinearMap (LinearMap.adjoint B.symm.toLinearMap x) = x
    rw [← LinearMap.comp_apply,← LinearMap.adjoint_comp]
    have h : B.symm.toLinearMap.comp B.toLinearMap = LinearMap.id := by
      ext y
      exact B.symm_apply_apply _
    rw [h,LinearMap.adjoint_id]
    rfl

lemma adj_pair (B : Action V) (x y : V) :
    inner ℝ (adj B y) x = inner ℝ y (B x) := LinearMap.adjoint_inner_left _ _ _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma nz_unit (x : Sphere V) : (x : V) ≠ 0 :=
  norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)

def next (B : Action V) : C(Sphere V,Sphere V) where
  toFun x := ⟨normalize (B x),normalized (B.map_ne_zero_iff.mpr (nz_unit x))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous (fun x : Sphere V ↦ B x.1) :=
      B.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
    exact (h.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr
      (B.map_ne_zero_iff.mpr (nz_unit x)))).smul h

def slice (U : Submodule ℝ V) : Set (Sphere V) := {x | (x : V) ∈ U}

variable [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)]

lemma meas_slice (U : Submodule ℝ V) : MeasurableSet (slice U) :=
  (U.closed_of_finiteDimensional.preimage continuous_subtype_val).measurableSet

omit [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
lemma next_slice (B : Action V) (U : Submodule ℝ V) :
    next B ⁻¹' slice U = slice (U.comap B.toLinearMap) := by
  ext x
  change ‖B x‖⁻¹ • B (x : V) ∈ U ↔ B (x : V) ∈ U
  exact U.smul_mem_iff (inv_ne_zero (RowWalk.norm_pos B x.property).ne')

variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]

def Steady (p : Measure L) (T : L → Action V) (μ : Measure (Sphere V)) : Prop :=
  ∀ E : Set (Sphere V), MeasurableSet E →
    μ.real E = ∑ i, p.real {i} * μ.real (next (adj (T i)) ⁻¹' E)

theorem dual_stationary (p : Measure L) [IsProbabilityMeasure p]
    (T : L → Action V) (x : Sphere V) :
    ∃ μ : Measure (Sphere V), IsProbabilityMeasure μ ∧ Steady p T μ := by
  letI := compact_unit V
  obtain ⟨ν,h⟩ := stationary p (fun i ↦ next (adj (T i))) x
  refine ⟨ν,inferInstance,fun E hE ↦ ?_⟩
  exact (congrArg (fun m : Measure (Sphere V) ↦ m.real E) h.symm).trans
    (push_event _ _ _ hE)

end SphereLaw

section Smallest

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)]
    {μ : Measure (Sphere V)} [IsProbabilityMeasure μ]
    {r : ℕ}

abbrev Layer (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r : ℕ) :=
  {U : Submodule ℝ V // dimensionOf U = r ∧ U ≠ ⊤}

def masses (μ : Measure (Sphere V)) (U : Layer V r) := μ.real (slice U.val)

def Charged (μ : Measure (Sphere V)) (r : ℕ) := ∃ U : Layer V r, 0 < masses μ U

omit [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
lemma meet_drop (U W : Layer V r) (h : U ≠ W) : dimensionOf (U.val ⊓ W.val) < r := by
  have lt : U.val ⊓ W.val < U.val := by
    refine lt_of_le_not_ge inf_le_left (fun hh ↦ h ?_)
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (hh.trans inf_le_right)
      (U.property.1.trans W.property.1.symm))
  exact (Submodule.finrank_lt_finrank_of_lt lt).trans_eq U.property.1

omit [BorelSpace (Sphere V)] in
lemma disjoint_slices (hl : ∀ m < r, ¬Charged μ m) {U W : Layer V r} (h : U ≠ W) :
    AEDisjoint μ (slice U.val) (slice W.val) := by
  have ht : U.val ⊓ W.val ≠ ⊤ := fun e ↦ U.property.2 (le_antisymm le_top (e.ge.trans inf_le_left))
  let Z : Layer V (dimensionOf (U.val ⊓ W.val)) := ⟨_,rfl,ht⟩
  have hx : μ.real (slice Z.val) = 0 :=
    le_antisymm (not_lt.mp (fun hh ↦ hl _ (meet_drop U W h) ⟨Z,hh⟩)) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hx

theorem finite_heavy (hl : ∀ m < r, ¬Charged μ m) {c : ℝ} (hc : 0 < c) :
    Set.Finite {U : Layer V r | c ≤ masses μ U} := by
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion₀ μ
    (ENNReal.ofReal_pos.mpr hc) (As := fun U : Layer V r ↦ slice U.val)
    (fun U ↦ (meas_slice U.val).nullMeasurableSet)
    (fun _ _ h ↦ disjoint_slices hl h) (measure_ne_top _ _)
  refine h.subset fun U hu ↦ ?_
  have hh := ENNReal.ofReal_le_ofReal (show c ≤ μ.real (slice U.val) from hu)
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh

theorem peak (hl : ∀ m < r, ¬Charged μ m) (h : Charged μ r) :
    ∃ c : ℝ, 0 < c ∧ (∀ U : Layer V r, masses μ U ≤ c) ∧
      Set.Finite {U : Layer V r | masses μ U = c} ∧
      Set.Nonempty {U : Layer V r | masses μ U = c} := by
  obtain ⟨Y,hy⟩ := h
  let S := {U : Layer V r | masses μ Y ≤ masses μ U}
  have hs : S.Finite := finite_heavy hl hy
  have hY : Y ∈ hs.toFinset := hs.mem_toFinset.mpr (le_refl (masses μ Y))
  obtain ⟨Z,_,hm⟩ := hs.toFinset.exists_max_image (masses μ) ⟨Y,hY⟩
  have hyz := hm _ hY
  refine ⟨masses μ Z,hy.trans_le hyz,?_,?_,⟨Z,rfl⟩⟩
  · intro U
    rcases le_total (masses μ Y) (masses μ U) with h|h
    · exact hm U (hs.mem_toFinset.mpr h)
    · exact h.trans hyz
  · exact hs.subset fun U hu ↦ hyz.trans_eq (show masses μ U = masses μ Z from hu).symm

end Smallest

section Diffuse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)]
    {μ : Measure (Sphere V)} [IsProbabilityMeasure μ]
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p]
    {T : L → Action V}
    {r : ℕ}
open scoped InnerProductSpace

def back (B : Action V) (U : Layer V r) : Layer V r :=
  ⟨U.val.comap B.toLinearMap,by
    rw [Submodule.comap_equiv_eq_map_symm,move_rank]
    exact U.property.1,by
    intro e
    apply U.property.2
    apply le_antisymm le_top
    intro y _
    have h : B.symm y ∈ U.val.comap B.toLinearMap := e.symm ▸ Submodule.mem_top
    simpa using (Submodule.mem_comap.mp h)⟩

lemma strict_mean (hp : ∀ i, 0 < p.real {i}) {f : L → ℝ} {c : ℝ}
    (hm : ∀ i, f i ≤ c) (he : c = ∑ i, p.real {i} * f i) (i : L) : f i = c := by
  refine le_antisymm (hm i) (not_lt.mp fun hi ↦ ?_)
  have h : ∑ i, p.real {i} * f i < ∑ i, p.real {i} * c :=
    Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hm j) (hp j).le)
      ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left hi (hp i)⟩
  rw [← he,← Finset.sum_mul,Address.sum_weights p,one_mul] at h
  exact lt_irrefl _ h

omit [IsProbabilityMeasure μ] in
theorem Steady.peak_invariant (h : Steady p T μ) (hp : ∀ i, 0 < p.real {i}) {c : ℝ}
    (hm : ∀ W : Layer V r, masses μ W ≤ c) (U : Layer V r) (hu : masses μ U = c)
    (i : L) : masses μ (back (adj (T i)) U) = c := by
  refine strict_mean hp (f := fun j ↦ masses μ (back (adj (T j)) U)) (fun j ↦ hm _) ?_ i
  refine hu.symm.trans ((h _ (meas_slice U.val)).trans ?_)
  exact Finset.sum_congr rfl fun j _ ↦ by rw [next_slice]; rfl

theorem Steady.null_slice (h : Steady p T μ) (hp : ∀ i, 0 < p.real {i})
    (hs : Strong (plain T)) (Y : Submodule ℝ V) (hy : Y ≠ ⊤) :
    μ (slice Y) = 0 := by
  by_contra hn
  have hE : ∃ r : ℕ, Charged μ r :=
    ⟨dimensionOf Y,⟨Y,rfl,hy⟩,ENNReal.toReal_pos hn (measure_ne_top _ _)⟩
  let r := Nat.find hE
  obtain ⟨c,hc,hm,hf,⟨U,hU⟩⟩ := peak (r := r) (fun _ ht ↦ Nat.find_min hE ht) (Nat.find_spec hE)
  let G := {U : Layer V r | masses μ U = c}
  let F := (fun W : Layer V r ↦ W.valᗮ) '' G
  have hfin : F.Finite := hf.image _
  have htop : ∀ Z ∈ F, Z ≠ ⊤ := by
    rintro _ ⟨W,hw,rfl⟩ ht
    have he := W.val.orthogonal_eq_top_iff.mp ht
    have hem : slice W.val = ∅ := by
      rw [he]
      exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ nz_unit x hx
    change μ.real (slice W.val) = c at hw
    rw [hem,measureReal_empty] at hw
    exact hc.ne hw
  have hi (i : L) : MapsTo (plain T i) (covered F) (covered F) := by
    rintro x ⟨_,⟨W,hw,rfl⟩,hx⟩
    let Z := back (adj (T i)) W
    refine ⟨Z.valᗮ,⟨Z,h.peak_invariant hp hm W hw i,rfl⟩,(Z.val.mem_orthogonal _).mpr ?_⟩
    intro y hy'
    change inner ℝ y (T i x) = 0
    rw [← adj_pair]
    exact (W.val.mem_orthogonal _).mp hx _ hy'
  have hb : U.valᗮ ≠ ⊥ := fun e ↦ U.property.2 (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨x,hx,hne⟩ := U.valᗮ.ne_bot_iff.mp hb
  exact hne (hs F hfin htop hi x ⟨U.valᗮ,⟨U,hU,rfl⟩,hx⟩)

end Diffuse

section Tubes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)]
    {μ : Measure (Sphere V)} [IsProbabilityMeasure μ]

def tube (x : V) (t : ℝ) := {y : Sphere V | |inner ℝ x y.val| ≤ t}

omit [FiniteDimensional ℝ V] in
lemma tube_meas (x : V) (t : ℝ) : MeasurableSet (tube x t) :=
  (isClosed_le (by fun_prop : Continuous fun y : Sphere V ↦ |inner ℝ x y.val|)
    continuous_const).measurableSet

def thin (m : ℕ) := 1 / ((m:ℝ)+1)

lemma thin_positive (m : ℕ) : 0 < thin m := by unfold thin; positivity

lemma thin_zero : Tendsto thin atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

omit [FiniteDimensional ℝ V] in
theorem small_at (hn : ∀ U : Submodule ℝ V, U ≠ ⊤ → μ (slice U) = 0)
    (x : Sphere V) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ μ.real (tube x.val t) < ε := by
  let K := LinearMap.ker (innerₗ V x.val)
  have hk : K ≠ ⊤ := by
    intro h
    have hm : (x:V) ∈ K := h.symm ▸ Submodule.mem_top
    change inner ℝ x.val x.val = 0 at hm
    rw [real_inner_self_eq_norm_sq,x.property] at hm
    norm_num at hm
  let F (m : ℕ) := tube x.val (thin m)
  have hi : (⋂ m, F m) ⊆ slice K := by
    intro y hy
    change inner ℝ x.val y.val = 0
    apply abs_nonpos_iff.mp
    exact ge_of_tendsto' thin_zero (fun m ↦ Set.mem_iInter.mp hy m)
  have hz := measure_mono_null hi (hn K hk)
  have hm : Antitone F := by
    intro i j hij y hy
    refine le_trans (show |inner ℝ x.val y.val| ≤ thin j from hy) ?_
    unfold thin
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (s := F) (fun m ↦ (tube_meas _ _).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  rw [hz] at ht
  have hs := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hs
  obtain ⟨m,h⟩ := (hs.eventually (gt_mem_nhds he)).exists
  exact ⟨thin m,thin_positive m,h⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace (Sphere V)] [BorelSpace (Sphere V)] in
theorem tube_move (x z : Sphere V) {s t : ℝ} (h : dist x z + s ≤ t) :
    tube x.val s ⊆ tube z.val t := by
  intro y hy
  have hh := abs_real_inner_le_norm (x.val-z.val) y.val
  rw [inner_sub_left,y.property,mul_one] at hh
  change |inner ℝ x.val y.val| ≤ s at hy
  change |inner ℝ z.val y.val| ≤ t
  rw [Subtype.dist_eq,dist_eq_norm] at h
  exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2]))

theorem uniform_tube (hn : ∀ U : Submodule ℝ V, U ≠ ⊤ → μ (slice U) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : Sphere V, μ.real (tube x.val t) < ε := by
  by_contra! h
  choose u hu using fun m ↦ h _ (thin_positive m)
  letI := compact_unit V
  obtain ⟨x,_,j,hj,ht⟩ := isCompact_univ.tendsto_subseq (x := u) (fun _ ↦ mem_univ _)
  obtain ⟨t,hp,hb⟩ := small_at hn x he
  have hlim := (ht.dist (tendsto_const_nhds (x := x))).add (thin_zero.comp hj.tendsto_atTop)
  have h₁ : dist x x + 0 < t := by simpa using hp
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds h₁)).exists
  exact (hu (j k)).not_gt
    ((measureReal_mono (tube_move (u (j k)) x hk.le)).trans_lt hb)

end Tubes

end Escape
end
