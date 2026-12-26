import CutOverlaps.BorderStateMaps
import CutOverlaps.JunctionNoise

/-! Independent half-line noise and the single shared state at the cut. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

abbrev Side (m k B N : ℕ) [NeZero m] :=
  Stream (Letter m k B N) × Stream (Noise m k B)

abbrev firstLaw (o : Data m k B N J ε τ χ Ω) := o.p.pair.fst.prod (half m k B)
abbrev lastLaw (o : Data m k B N J ε τ χ Ω) := o.p.pair.snd.prod (half m k B)

def stateAt (u : Stream (Noise m k B)) := (u 0).1

theorem uniform :
    MeasurePreserving stateAt (half m k B) (Digit.flat m) := by
  have ev : MeasurePreserving (fun z : Stream (Noise m k B) => z 0)
      (half m k B) (draw m k B) :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
  exact measurePreserving_fst.comp ev

def hiddenPast (z : Tracks m k B N) := ((z.2 0).1,past z.1,past z.2)
def hiddenFuture (z : Tracks m k B N) := (future z.1,future z.2)

theorem hidden_left (o : Data m k B N J ε τ χ Ω) :
    MeasurePreserving hiddenPast (input o.p) ((Digit.flat m).prod (firstLaw o)) := by
  let ν := half m k B
  have select : MeasurePreserving Prod.fst o.p.pair o.p.pair.fst :=
    ⟨measurable_fst,rfl⟩
  have step := (select.prod (MeasurePreserving.id (ν.prod ν))).comp (split_input o.p)
  have align := ((measurePreserving_prodAssoc o.p.pair.fst ν ν).symm
    MeasurableEquiv.prodAssoc).comp step
  have sw := Measure.measurePreserving_swap.comp align
  have key := ((uniform (m := m) (k := k) (B := B)).prod
    (MeasurePreserving.id (firstLaw o))).comp sw
  exact key

theorem hidden_right (o : Data m k B N J ε τ χ Ω) :
    MeasurePreserving hiddenFuture (input o.p) (lastLaw o) := by
  have select : MeasurePreserving Prod.snd o.p.pair o.p.pair.snd :=
    ⟨measurable_snd,rfl⟩
  exact (select.prod measurePreserving_snd).comp (split_input o.p)

end CutOverlaps.History.Junction.Border
end

/-! After separating the two noise streams, the record likelihood is unchanged. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

theorem weight_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure X} {σ : Measure Y} {T : X → Y} {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (mp : MeasurePreserving T ρ σ) (mf : Measurable f) (mg : Measurable g)
    (eq : ∀ᵐ x ∂ρ, f x = g (T x)) :
    MeasurePreserving T (ρ.withDensity f) (σ.withDensity g) := by
  refine ⟨mp.measurable,Measure.ext_of_lintegral _ fun a ma => ?_⟩
  rw [lintegral_map ma mp.measurable,
    lintegral_withDensity_eq_lintegral_mul _ mf (show Measurable (fun x => a (T x)) from ma.comp mp.measurable),
    lintegral_withDensity_eq_lintegral_mul _ mg ma,←mp.lintegral_comp (show Measurable (g * a) from mg.mul ma)]
  apply lintegral_congr_ae
  filter_upwards [eq] with x hx using congrArg (· * a (T x)) hx

def liftPair (z : Tracks m k B N) : Side m k B N × Side m k B N :=
  ((past z.1,past z.2),hiddenFuture z)

def rateAt (o : Data m k B N J ε τ χ Ω) (z : Side m k B N × Side m k B N) :=
  ENNReal.ofReal (o.g (z.1.1,z.2.1))

omit [NeZero k] [NeZero B] in
theorem rateAt_m (o : Data m k B N J ε τ χ Ω) : Measurable (rateAt o) :=
  (o.rows.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).ennreal_ofReal

theorem lift_pair (o : Data m k B N J ε τ χ Ω) :
    MeasurePreserving liftPair (input o.p)
      (((firstLaw o).prod (lastLaw o)).withDensity (rateAt o)) := by
  have regroup : MeasurePreserving Refresh.regroup
      (o.p.pair.prod ((half m k B).prod (half m k B)))
      (((firstLaw o).prod (lastLaw o)).withDensity (rateAt o)) := by
    have h := o.rows.measurable.ennreal_ofReal
    rw [o.rows.density,prod_withDensity_left h]
    exact weight_map (Refresh.regrouping _ _ _ _) (h.comp measurable_fst)
      (rateAt_m o) (Eventually.of_forall fun _ => rfl)
  exact regroup.comp (split_input o.p)

end CutOverlaps.History.Junction.Border
end

/-! Both decoders work with respect to the independent reference marginals. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

def outputL (P : Finset (Record.Code N)) (u : Fin m × Side m k B N) :=
  emitPast P u.1 u.2.1 u.2.2
def outputR (P : Finset (Record.Code N)) (v : Side m k B N) :=
  emitFuture P v.1 v.2
def start (v : Side m k B N) := stateAt v.2

omit [NeZero k] [NeZero B] in
theorem start_m : Measurable (start (m := m) (k := k) (B := B) (N := N)) :=
  ((measurable_pi_apply _).comp measurable_snd).fst

theorem same_tape {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] [MeasurableEq T]
    {f g : X → Stream T} (mf : Measurable f) (mg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  simp only [funext_iff,setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((measurable_pi_apply i).comp mf) ((measurable_pi_apply i).comp mg)

structure Reads (o : Data m k B N J ε τ χ Ω) (d : Readers o.P m k B) : Prop where
  left : ∀ᵐ u ∂(Digit.flat m).prod (firstLaw o),
    d.left (outputL o.P u) = u.1 ∧ d.pastRecord (outputL o.P u) = u.2.1
  right : ∀ᵐ v ∂lastLaw o,
    d.right (outputR o.P v) = start v ∧ d.futureRecord (outputR o.P v) = v.1

theorem decoding (o : Data m k B N J ε τ χ Ω) (high : 1/(N:ℝ) + 2*τ < 1/2) :
    ∃ d : Readers o.P m k B, Reads o d := by
  obtain ⟨d,h⟩ := readers o high
  refine ⟨d,?_,?_⟩
  · have ml : Measurable (outputL (m := m) (k := k) (B := B) o.P) := emitPast_m _
    rw [←(hidden_left o).map_eq]
    apply (ae_map_iff (hidden_left o).measurable.aemeasurable
      ((measurableSet_eq_fun (d.left_m.comp ml) measurable_fst).inter
        (same_tape (d.pastRecord_m.comp ml)
          (measurable_fst.comp measurable_snd)))).mpr
    filter_upwards [h] with z hz
    rw [past_eq] at hz
    exact ⟨hz.1,hz.2.2.1⟩
  · have mr : Measurable (outputR (m := m) (k := k) (B := B) o.P) := emitFuture_m _
    rw [←(hidden_right o).map_eq]
    apply (ae_map_iff (hidden_right o).measurable.aemeasurable
      ((measurableSet_eq_fun (d.right_m.comp mr) start_m).inter
        (same_tape (d.futureRecord_m.comp mr) measurable_fst))).mpr
    filter_upwards [h] with z hz
    rw [future_eq] at hz
    exact ⟨hz.2.1,hz.2.2.2⟩

end CutOverlaps.History.Junction.Border
end

/-! The output marginals and the true output pair, before imposing absolute continuity. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

abbrev visible (o : Data m k B N J ε τ χ Ω) := (input o.p).map (observe o.P)
abbrev shown (o : Data m k B N J ε τ χ Ω) :=
  (visible o).map (CommonStates.Process.cut 0)

instance visible_prob (o : Data m k B N J ε τ χ Ω) : IsProbabilityMeasure (visible o) :=
  Measure.isProbabilityMeasure_map (observe_m _).aemeasurable

instance shown_prob (o : Data m k B N J ε τ χ Ω) : IsProbabilityMeasure (shown o) :=
  Measure.isProbabilityMeasure_map (CommonStates.Process.m_cut _).aemeasurable

theorem left_mp (o : Data m k B N J ε τ χ Ω) :
    MeasurePreserving (outputL o.P) ((Digit.flat m).prod (firstLaw o)) (shown o).fst := by
  have ml : Measurable (outputL (m := m) (k := k) (B := B) o.P) := emitPast_m _
  refine ⟨ml,?_⟩
  rw [←(hidden_left o).map_eq,Measure.map_map ml (hidden_left o).measurable,
    Measure.fst,shown,Measure.map_map measurable_fst (CommonStates.Process.m_cut _),
    visible,Measure.map_map _ (observe_m _)]
  · exact congrArg (Measure.map · (input o.p)) (funext fun z => (past_eq o.P z).symm)
  · exact past_m

theorem right_mp (o : Data m k B N J ε τ χ Ω) :
    MeasurePreserving (outputR o.P) (lastLaw o) (shown o).snd := by
  have mr : Measurable (outputR (m := m) (k := k) (B := B) o.P) := emitFuture_m _
  refine ⟨mr,?_⟩
  rw [←(hidden_right o).map_eq,Measure.map_map mr (hidden_right o).measurable,
    Measure.snd,shown,Measure.map_map measurable_snd (CommonStates.Process.m_cut _),
    visible,Measure.map_map _ (observe_m _)]
  · exact congrArg (Measure.map · (input o.p)) (funext fun z => (future_eq o.P z).symm)
  · exact future_m

def expose (P : Finset (Record.Code N)) (z : Side m k B N × Side m k B N) :=
  (outputL P (start z.2,z.1),outputR P z.2)

theorem expose_mp (o : Data m k B N J ε τ χ Ω) :
    MeasurePreserving (expose o.P)
      (((firstLaw o).prod (lastLaw o)).withDensity (rateAt o)) (shown o) := by
  have me : Measurable (expose (m := m) (k := k) (B := B) o.P) :=
    ((left_mp o).measurable.comp ((start_m.comp measurable_snd).prodMk
      measurable_fst)).prodMk ((right_mp o).measurable.comp measurable_snd)
  refine ⟨me,?_⟩
  rw [←(lift_pair o).map_eq,Measure.map_map me (lift_pair o).measurable,
    shown,visible,Measure.map_map (CommonStates.Process.m_cut _) (observe_m _)]
  exact congrArg (Measure.map · (input o.p)) (funext fun z =>
    Prod.ext (past_eq o.P z).symm (future_eq o.P z).symm)

end CutOverlaps.History.Junction.Border
end

/-! Restriction to one shared state cancels the uniform averaging factor. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

theorem pick (s : Fin m) (f : Fin m → ℝ≥0∞) (a : ℝ≥0∞) :
    ∫⁻ i, (if i = s then (m:ℝ≥0∞)*a else 0) * f i ∂Digit.flat m = a * f s := by
  have eq : (fun i => (if i = s then (m:ℝ≥0∞)*a else 0) * f i) =
      ({s} : Set (Fin m)).indicator (fun i => (m:ℝ≥0∞)*a*f i) := by
    funext i
    by_cases h : i = s <;> simp [h,indicator]
  rw [eq,lintegral_indicator (measurableSet_singleton _),lintegral_singleton,Digit.single,
    one_div]
  calc
    _ = (m:ℝ≥0∞)*(m:ℝ≥0∞)⁻¹*(a*f s) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne _))
      (by finiteness),one_mul]

theorem one_state {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (s : Fin m) {a : X → ℝ≥0∞} (ma : Measurable a)
    {F : Fin m × X → ℝ≥0∞} (mF : Measurable F) :
    (∫⁻ u, (if u.1 = s then (m:ℝ≥0∞)*a u.2 else 0) * F u ∂(Digit.flat m).prod μ) =
      ∫⁻ x, a x * F (s,x) ∂μ := by
  have test : Measurable (fun u : Fin m × X =>
      (if u.1 = s then (m:ℝ≥0∞)*a u.2 else 0) * F u) :=
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_const.mul (ma.comp measurable_snd)) measurable_const).mul mF
  rw [lintegral_prod_symm _ test.aemeasurable]
  exact lintegral_congr fun x => pick s (fun i => F (i,x)) (a x)

def likelihood (o : Data m k B N J ε τ χ Ω) (d : Readers o.P m k B)
    (z : Stream (A m k B o.P) × Stream (A m k B o.P)) :=
  if d.left z.1 = d.right z.2 then (m:ℝ) * o.g (d.pastRecord z.1,d.futureRecord z.2) else 0

theorem likelihood_m (o : Data m k B N J ε τ χ Ω) (d : Readers o.P m k B) :
    Measurable (likelihood o d) :=
  Measurable.ite (measurableSet_eq_fun (d.left_m.comp measurable_fst)
    (d.right_m.comp measurable_snd)) (measurable_const.mul (o.rows.measurable.comp
      ((d.pastRecord_m.comp measurable_fst).prodMk (d.futureRecord_m.comp measurable_snd))))
      measurable_const

theorem likelihood_pos (o : Data m k B N J ε τ χ Ω) (d : Readers o.P m k B)
    (z : Stream (A m k B o.P) × Stream (A m k B o.P)) : 0 ≤ likelihood o d z := by
  unfold likelihood
  split
  · exact mul_nonneg (by positivity) (o.rows.nonnegative _)
  exact le_rfl

end CutOverlaps.History.Junction.Border
end

/-! A pointwise formula for a past section, including futures outside the decoding set. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

def observeAt (P : Finset (Record.Code N)) (s : Fin m) (u : Side m k B N) :=
  outputL P (s,u)

omit [NeZero k] [NeZero B] in
theorem observeAt_m (s : Fin m) (P : Finset (Record.Code N)) :
    Measurable (observeAt (k := k) (B := B) P s) :=
  (emitPast_m P).comp (measurable_const.prodMk measurable_id)

theorem Reads.section_integral (h : Reads o d) (y : Stream (A m k B o.P))
    {F : Stream (A m k B o.P) → ℝ≥0∞} (mf : Measurable F) :
    (∫⁻ x, ENNReal.ofReal (likelihood o d (x,y)) * F x ∂(shown o).fst) =
    ∫⁻ t, ENNReal.ofReal (o.g (t.1,d.futureRecord y)) *
      F (observeAt o.P (d.right y) t) ∂firstLaw o := by
  have mn : Measurable (fun x => ENNReal.ofReal (likelihood o d (x,y)) * F x) :=
    (((likelihood_m o d).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal).mul mf
  have mw : Measurable (fun t : Side m k B N => ENNReal.ofReal (o.g (t.1,d.futureRecord y))) :=
    (o.rows.measurable.comp (measurable_fst.prodMk measurable_const)).ennreal_ofReal
  rw [←(left_mp o).lintegral_comp mn]
  refine Eq.trans ?_ (one_state (firstLaw o) (d.right y) mw (mf.comp (left_mp o).measurable))
  apply lintegral_congr_ae
  filter_upwards [h.left] with u hu
  simp only [Function.comp_apply,likelihood,hu.1,hu.2]
  split <;> simp [ENNReal.ofReal_mul (Nat.cast_nonneg m)]

def conditional (o : Data m k B N J ε τ χ Ω) (d : Readers o.P m k B)
    (y : Stream (A m k B o.P)) :=
  (shown o).fst.withDensity (fun x => ENNReal.ofReal (likelihood o d (x,y)))

theorem Reads.conditional_eq (h : Reads o d) (y : Stream (A m k B o.P)) :
    conditional o d y =
      ((Record.row o.p o.g (d.futureRecord y)).prod (half m k B)).map
        (observeAt o.P (d.right y)) := by
  have mw : Measurable (fun x => ENNReal.ofReal (o.g (x,d.futureRecord y))) :=
    (o.rows.measurable.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have mn : Measurable (fun x => ENNReal.ofReal (likelihood o d (x,y))) :=
    ((likelihood_m o d).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F mf => ?_
  rw [conditional,lintegral_withDensity_eq_lintegral_mul _ mn mf,Pi.mul_def,
    h.section_integral y mf,Record.row,prod_withDensity_left mw,
    lintegral_map mf (observeAt_m _ _)]
  exact (lintegral_withDensity_eq_lintegral_mul (firstLaw o) (mw.comp measurable_fst)
    (mf.comp (observeAt_m _ _))).symm

end CutOverlaps.History.Junction.Border
end

/-! The two readers identify the density of the true visible path relative to its independent halves. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

theorem Reads.density (h : Reads o d) :
    shown o = ((shown o).fst.prod (shown o).snd).withDensity
      (fun z => ENNReal.ofReal (likelihood o d z)) := by
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have mL := (likelihood_m o d).ennreal_ofReal
  have mw : Measurable (fun z => ENNReal.ofReal (likelihood o d z) * F z) := mL.mul mF
  have me : Measurable (fun z => rateAt o z * F (expose o.P z)) :=
    (rateAt_m o).mul (mF.comp (expose_mp o).measurable)
  rw [←(expose_mp o).lintegral_comp mF,
    lintegral_withDensity_eq_lintegral_mul _ (rateAt_m o)
      (show Measurable (fun z => F (expose o.P z)) from mF.comp (expose_mp o).measurable),
    lintegral_withDensity_eq_lintegral_mul _ mL mF,Pi.mul_def,Pi.mul_def,
    lintegral_prod_symm _ me.aemeasurable,lintegral_prod_symm _ mw.aemeasurable,
    ←(right_mp o).lintegral_comp mw.lintegral_prod_left]
  apply lintegral_congr_ae
  filter_upwards [h.right] with v hv
  have mf : Measurable (fun x => F (x,outputR o.P v)) :=
    mF.comp (measurable_id.prodMk measurable_const)
  have row := h.section_integral (outputR o.P v) mf
  rw [hv.1,hv.2] at row
  exact row.symm

theorem Reads.domination (h : Reads o d) :
    visible o ≪ joint (visible o) 0 := by
  apply ac_of_pair
  change shown o ≪ (shown o).fst.prod (shown o).snd
  conv_lhs => rw [h.density]
  exact withDensity_absolutelyContinuous _ _

def Reads.law (h : Reads o d) : Law (A m k B o.P) :=
  ⟨visible o,ergodic o,h.domination⟩

theorem Reads.preserves (h : Reads o d) :
    MeasurePreserving (observe o.P) (input o.p) h.law.μ :=
  ⟨observe_m _,rfl⟩

theorem Reads.probability (h : Reads o d) (y : Stream (A m k B o.P)) :
    IsProbabilityMeasure (conditional o d y) := by
  rw [h.conditional_eq]
  letI := o.rows.probability (d.futureRecord y)
  exact Measure.isProbabilityMeasure_map (observeAt_m _ _).aemeasurable

end CutOverlaps.History.Junction.Border
end

/-! A common subprobability for every finite family of sections with the same decoded state. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

theorem lift_order {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} (h : μ ≤ ν) (ξ : Measure Y) [IsProbabilityMeasure ξ] :
    μ.prod ξ ≤ ν.prod ξ := by
  refine Measure.le_iff.mpr fun U hu => ?_
  rw [Measure.prod_apply hu,Measure.prod_apply hu]
  exact lintegral_mono' h le_rfl

theorem Reads.common (h : Reads o d) (F : Finset (Stream (A m k B o.P))) (s : Fin m)
    (hs : ∀ y ∈ F, d.right y = s) :
    ∃ ν : Measure (Stream (A m k B o.P)), (∀ y ∈ F, ν ≤ conditional o d y) ∧
      ν univ ≤ 1 ∧ 0 < ν univ ∧ (F.card ≤ J → 1-τ < ν.real univ) := by
  obtain ⟨μ,dom,bd,pos,big⟩ := o.rows.common (F.image d.futureRecord)
  let ν := (μ.prod (half m k B)).map (observeAt o.P s)
  have mass : ν univ = μ univ := by
    unfold ν
    rw [Measure.map_apply (observeAt_m _ _) MeasurableSet.univ,
      preimage_univ,Measure.prod_apply MeasurableSet.univ]
    simp
  refine ⟨ν,?_,mass.symm ▸ bd,mass.symm ▸ pos,?_⟩
  · intro y hy
    rw [h.conditional_eq,hs y hy]
    exact Measure.map_mono (lift_order (dom _ (Finset.mem_image_of_mem _ hy))
      (half m k B)) (observeAt_m _ _)
  intro small
  rw [Measure.real,mass]
  exact big (Finset.card_image_le.trans small)

end CutOverlaps.History.Junction.Border
end

/-! The shared symbol is a factor of the maximal readout. Every positive state has a representative future. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

theorem Reads.matches (h : Reads o d) :
    ∀ᵐ z ∂shown o, d.left z.1 = d.right z.2 := by
  rw [h.density,ae_withDensity_iff (likelihood_m o d).ennreal_ofReal]
  refine Eventually.of_forall fun z nz => by_contra fun ne => nz ?_
  simp [likelihood,ne]

theorem Reads.projection (h : Reads o d) :
    ∃ f : ℕ → Fin m, ∀ᵐ y ∂(shown o).snd, d.right y = f (h.law.right y) := by
  have matchPath : ∀ᵐ z ∂h.law.μ, d.left (past z) = d.right (future z) :=
    ae_of_ae_map (CommonStates.Process.m_cut _).aemeasurable h.matches
  obtain ⟨f,fac⟩ := h.law.factor d.left_m d.right_m matchPath
  have mp : MeasurePreserving future h.law.μ (shown o).snd := by
    refine ⟨future_m,?_⟩
    rw [Measure.snd,shown,Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
    rfl
  refine ⟨f,pushed mp (measurableSet_eq_fun d.right_m
    ((measurable_of_countable f).comp h.law.right_m)) ?_⟩
  filter_upwards [matchPath,fac,h.law.agree] with z hz hf ha
  exact hz.symm.trans (hf.trans (congrArg f ha))

theorem Reads.support (h : Reads o d) :
    ∀ᵐ y ∂(shown o).snd, ∀ᵐ x ∂conditional o d y, h.law.left x = h.law.right y := by
  have same : ∀ᵐ z ∂shown o, h.law.left z.1 = h.law.right z.2 :=
    (CommonStates.Readout.greatest h.law.pair).agree
  rw [h.density,ae_withDensity_iff (likelihood_m o d).ennreal_ofReal] at same
  have rev : ∀ᵐ z ∂((shown o).snd.prod (shown o).fst).map Prod.swap,
      ENNReal.ofReal (likelihood o d z) ≠ 0 → h.law.left z.1 = h.law.right z.2 := by
    rw [Measure.prod_swap]
    exact same
  have sections := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable rev)
  filter_upwards [sections] with y hy
  exact (ae_withDensity_iff
    (((likelihood_m o d).comp (measurable_id.prodMk (measurable_const (a := y)))).ennreal_ofReal)).mpr hy

theorem Reads.witness (h : Reads o d) {P : Stream (A m k B o.P) → Prop}
    (good : ∀ᵐ y ∂(shown o).snd, P y) (i : ℕ) (hi : i ∈ h.law.active) :
    ∃ y, P y ∧ h.law.right y = i := by
  have gp : ∀ᵐ z ∂h.law.μ, P (future z) :=
    ae_of_ae_map (CommonStates.Process.m_cut _).aemeasurable
      (ae_of_ae_map measurable_snd.aemeasurable good)
  have ne : (h.law.μ.restrict (h.law.cell i)) ≠ 0 := fun no => hi (Measure.restrict_eq_zero.mp no)
  letI : NeZero (h.law.μ.restrict (h.law.cell i)) := ⟨ne⟩
  obtain ⟨z,hz,hc⟩ := ((ae_restrict_of_ae (gp.and h.law.agree)).and
    (ae_restrict_mem (h.law.cell_m i))).exists
  exact ⟨future z,hz.1,hz.2.symm.trans hc⟩

end CutOverlaps.History.Junction.Border
end

/-! Every value of the shared symbol occurs on any prescribed set of full future measure. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

theorem Reads.active_right (h : Reads o d) :
    ∀ᵐ y ∂(shown o).snd, h.law.right y ∈ h.law.active := by
  have mp : MeasurePreserving future h.law.μ (shown o).snd := by
    refine ⟨future_m,?_⟩
    rw [Measure.snd,shown,Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
    rfl
  apply pushed mp (h.law.right_m (Set.to_countable _).measurableSet)
  filter_upwards [h.law.agree,h.law.active_ae] with z ha hz
  rwa [←ha]

theorem Reads.uniform_right (h : Reads o d) :
    MeasurePreserving d.right (shown o).snd (Digit.flat m) := by
  have hs : MeasurePreserving start (lastLaw o) (Digit.flat m) :=
    uniform.comp measurePreserving_snd
  refine ⟨d.right_m,?_⟩
  rw [←(right_mp o).map_eq,Measure.map_map d.right_m (right_mp o).measurable]
  exact (Measure.map_congr (h.right.mono fun _ hu => hu.1)).trans hs.map_eq

theorem Reads.full_range (h : Reads o d) {P : Stream (A m k B o.P) → Prop}
    (good : ∀ᵐ y ∂(shown o).snd, P y) (s : Fin m) :
    ∃ y, P y ∧ h.law.right y ∈ h.law.active ∧ d.right y = s := by
  by_contra! fail
  have miss : ∀ᵐ y ∂(shown o).snd, d.right y ≠ s := by
    filter_upwards [good,h.active_right] with y hy live using fail y hy live
  have null : Digit.flat m {s} = 0 := by
    rw [←h.uniform_right.map_eq,Measure.map_apply d.right_m (measurableSet_singleton _)]
    simpa [ae_iff] using miss
  rw [Digit.single,one_div] at null
  exact ENNReal.inv_ne_zero.mpr (by finiteness) null

end CutOverlaps.History.Junction.Border
end

/-! The finite state count follows from overlap of the rows, without any moment argument. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable {o : Data m k B N J ε τ χ Ω} {d : Readers o.P m k B}

theorem Reads.bijection (h : Reads o d) :
    ∃ f : ℕ → Fin m, Set.BijOn f h.law.active univ ∧
      ∀ᵐ y ∂(shown o).snd, d.right y = f (h.law.right y) := by
  obtain ⟨f,fac⟩ := h.projection
  refine ⟨f,⟨mapsTo_univ _ _,?_,?_⟩,fac⟩
  · intro i hi j hj eq
    obtain ⟨y,⟨fy,gy⟩,yi⟩ := h.witness (fac.and h.support) i hi
    obtain ⟨z,⟨fz,gz⟩,zj⟩ := h.witness (fac.and h.support) j hj
    have same : ∀ u ∈ ({y,z} : Finset _), d.right u = f i := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact fy.trans (congrArg f yi)
      exact fz.trans ((congrArg f zj).trans eq.symm)
    obtain ⟨ν,dom,_,pos,_⟩ := h.common _ _ same
    haveI : NeZero ν := ⟨fun no => by simp [no] at pos⟩
    have a : ∀ᵐ x ∂ν, h.law.left x = h.law.right y := (Measure.absolutelyContinuous_of_le (dom y (by simp))).ae_le gy
    have b : ∀ᵐ x ∂ν, h.law.left x = h.law.right z := (Measure.absolutelyContinuous_of_le (dom z (by simp))).ae_le gz
    obtain ⟨x,hx,hz⟩ := (a.and b).exists
    exact yi.symm.trans (hx.symm.trans (hz.trans zj))
  intro s _
  obtain ⟨y,fy,live,ys⟩ := h.full_range fac s
  exact ⟨h.law.right y,live,fy.symm.trans ys⟩

theorem Reads.count (h : Reads o d) :
    h.law.active.Finite ∧ h.law.active.ncard = m := by
  obtain ⟨f,hf,_⟩ := h.bijection
  have eq : h.law.active.ncard = m := by simpa using hf.ncard_eq
  refine ⟨?_,eq⟩
  by_contra bad
  exact (NeZero.ne m) (eq.symm.trans (Set.Infinite.ncard bad))

end CutOverlaps.History.Junction.Border
end
