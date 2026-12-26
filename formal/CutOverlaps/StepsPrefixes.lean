import CutOverlaps.JunctionCompatibility
import CutOverlaps.JunctionGrids
import CutOverlaps.JunctionInteger
import CutOverlaps.JunctionReduction
import CutOverlaps.JunctionSeparation
import CutOverlaps.StepsTurns

/-! A single scalar readout suffices for all signed directions. Reversing the order of the digits exactly cancels an adverse sign in each digit difference. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Frame
variable {d B : ℕ} [NeZero d]

def sumCoord (d : ℕ) : Space d →ₗ[ℝ] ℝ :=
  ∑ i : Fin d, (EuclideanSpace.proj i).toLinearMap

omit [NeZero d] in
theorem sum_axis (i : Fin d) : sumCoord d (axis i) = 1 := by
  rw [sumCoord,LinearMap.sum_apply]
  change ∑ j, axis i j = 1
  simp [at_axis]

def orderDigit (s : Bool) (z : Fin (B+1)) : Fin (B+1) := if s then z else z.rev

theorem order_inj (s : Bool) : Function.Injective (orderDigit (B := B) s) := by
  intro i j h
  cases s <;> simpa [orderDigit] using h

theorem rev_value (z : Fin (B+1)) :
    (z.rev.val:ℝ) = B - (z.val:ℝ) := by
  rw [Fin.val_rev,Nat.cast_sub (by omega : z.val+1 ≤ B+1)]
  push_cast
  ring

theorem difference (x : Background d) (i : ℕ) (z w : Fin (B+1)) :
    sumCoord d (term x i z) - sumCoord d (term x i w) =
      ((orderDigit (sign x i) z).val:ℝ) • ((B:ℝ)+1)⁻¹ -
      ((orderDigit (sign x i) w).val:ℝ) • ((B:ℝ)+1)⁻¹ := by
  cases h : sign x i <;>
    simp only [term,h,orderDigit,Bool.false_eq_true,if_false,if_true,map_smul,map_neg,
      sum_axis,smul_eq_mul,rev_value,scalar,digit,div_eq_mul_inv] <;> ring

theorem decode (b : 0 < B) (x : Background d) (z w : Path (Fin (B+1))) (n : ℕ)
    (e : points (family d b).f (chunk n (visible (zipper (x,z)))) 0 =
      points (family d b).f (chunk n (visible (zipper (x,w)))) 0) :
    ∀ i : Fin n, z i.val = w i.val := by
  rw [grouped,grouped] at e
  have h := congrArg (sumCoord d) e
  simp only [map_sum,map_smul] at h
  have nz : ((B:ℝ)+1)⁻¹ ∉ (⊥ : Submodule ℝ ℝ) :=
    show ((B:ℝ)+1)⁻¹ ≠ 0 by positivity
  have u := Peel.modular b nz (fun i : Fin n => orderDigit (sign x i.val) (z i.val))
    (fun i => orderDigit (sign x i.val) (w i.val))
    (x := fun i => sumCoord d (term x i.val (z i.val)))
    (y := fun i => sumCoord d (term x i.val (w i.val)))
    (fun i => difference x _ _ _) (sub_eq_zero.mpr h)
  exact fun i => order_inj _ (congrFun u i)

end CutOverlaps.History.Junction.Opposite
end

/-! A finite error report. The blank symbol covers every correct report. Even when the sign depends on the entire previous word, the entropy cost of the report tends uniformly to zero. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

abbrev Data (d B : ℕ) := Option (Bool × Fin d × Fin (B+1))
scoped instance dataMeasurable (d B : ℕ) : MeasurableSpace (Data d B) := ⊤
scoped instance dataDiscrete (d B : ℕ) : MeasurableSingletonClass (Data d B) :=
  ⟨fun _ => trivial⟩

variable {d B : ℕ} [NeZero d]

def mark (i : ℕ) (x : Tape d B) : Data d B :=
  if (x i).1.2.1 = 0 then none
  else some (sign (hints x) i,target (hints x) i,(x i).2)

theorem mark_m (i : ℕ) : Measurable (mark (d := d) (B := B) i) := by
  let f := fun t : Bool × Letter d B × Letter d B =>
    if t.2.2.1.2.1 = 0 then none else some (t.1,t.2.1.1.1 + t.2.2.1.2.1,t.2.2.2)
  exact (measurable_of_countable f).comp (((sign_m i).comp hints_m).prodMk
    ((measurable_pi_apply (X := fun _ : ℤ => Letter d B) 0).prodMk
      (measurable_pi_apply (X := fun _ : ℤ => Letter d B) i)))

def notice (d B : ℕ) [NeZero d] (i : ℕ) : Report (Tape d B) (Data d B) :=
  Report.point (mark_m i)

abbrev iid (d B : ℕ) [NeZero d] (a : Weight) := tape d 1 B Weight.uniform a

theorem blank_mass (d B : ℕ) [NeZero d] (a : Weight) (i : ℕ) :
    1 - a.val ≤ Report.mass (iid d B a) (notice d B i) none := by
  have mp : MeasurePreserving (fun x : Tape d B => (x i).1.2.1) (iid d B a) (a.pick d) :=
    measurePreserving_fst.comp (measurePreserving_snd.comp (measurePreserving_fst.comp
      (MeasurePreserving.mk (measurable_pi_apply _) (Measure.infinitePi_map_eval _ _))))
  have z : 1 - a.val ≤ (a.pick d).real {0} := by
    rw [a.at_zero]
    exact le_add_of_nonneg_right (mul_nonneg a.pos.le (by positivity))
  rw [←preReal mp (measurableSet_singleton _)] at z
  apply z.trans
  refine measureReal_mono ?_
  intro x hx
  change mark i x = none
  exact if_pos (show (x i).1.2.1 = 0 from hx)

def Cheap (d B : ℕ) [NeZero d] (a : Weight) (δ : ℝ) :=
  ∀ i, Report.H (iid d B a) (notice d B i) * Real.log 2 ≤ δ

theorem cheap (d B : ℕ) [NeZero d] {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ m in atTop, Cheap d B (Weight.rare m) δ := by
  let price := fun m i => Report.H (iid d B (Weight.rare m)) (notice d B i) * Real.log 2
  let pick := fun m => if h : ∃ i, δ < price m i then h.choose else 0
  have mass : Tendsto (fun m => Report.mass (iid d B (Weight.rare m)) (notice d B (pick m)) none)
      atTop (𝓝 1) := by
    have a := (tendsto_const_nhds (x := (1:ℝ))).sub Weight.rare_limit
    rw [sub_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds
      (fun _ => blank_mass _ _ _ _) (fun _ => measureReal_le_one)
  have small := Peel.calm _ _ _ mass
  filter_upwards [small.eventually (gt_mem_nhds pos)] with m hm
  intro i
  by_contra! high
  have hit : ∃ j, δ < price m j := ⟨i,high⟩
  have bad : δ < price m (pick m) := by
    rw [show pick m = hit.choose from dif_pos hit]
    exact hit.choose_spec
  exact bad.not_ge hm.le

end CutOverlaps.History.Junction.Opposite
end

/-! Refreshing the entire digit string costs at least n log M in ordinary map entropy. Hidden states and signs remain fixed under this resampling. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

abbrev law (d B : ℕ) [NeZero d] (a : Weight) := source d 1 B Weight.uniform a

def indices (n : ℕ) : Fin n → ℤ := fun i => i.val

theorem indices_inj (n : ℕ) : Function.Injective (indices n) := by
  intro i j e
  apply Fin.ext
  unfold indices at e
  exact_mod_cast e

attribute [local instance] Digit.flat_prob
variable (d : ℕ) [NeZero d] {B : ℕ} (b : 0 < B) (a : Weight)

theorem carrier : (maps d b).carrier (law d B a) = ⊤ :=
  Cost.carrier (full d 1 B Weight.uniform a) (spans d b)
    (state_count Weight.uniform a).1

theorem inject (n : ℕ) (x : Background d) (z : Path (Fin (B+1))) :
    Function.Injective (fun u =>
      (maps d b).observable (law d B a) ⊥ n
        (visible (zipper (x,Ribbon.write (indices n) z u)))) := by
  intro u v h
  have e := ((maps d b).observe_eq (law d B a) ⊥ n _ _).mp h 0
    (by rw [carrier]; exact AffineSubspace.mem_top _ _ _)
  rw [Submodule.mem_bot,sub_eq_zero] at e
  have k := decode b x _ _ n e
  apply (Ribbon.code (B+1) n).symm.injective
  funext i
  exact (Ribbon.write_in _ (indices_inj n) z u i).symm.trans
    ((k i).trans (Ribbon.write_in _ (indices_inj n) z v i))

theorem finite_lower (n : ℕ) :
    Real.log (B+1:ℕ) * n ≤ (maps d b).entropy (law d B a) ⊥ n := by
  let p := law d B a
  let R := (maps d b).observable p ⊥ n
  let L := Report.info p.μ R
  let ν := Line.independent (hidden d 1 Weight.uniform a)
  let μ := Ribbon.iid (B+1)
  let U : Background d × Path (Fin (B+1)) → Tape d B := visible ∘ zipper
  have mp : MeasurePreserving U (ν.prod μ) p.μ := zip_visible d 1 B Weight.uniform a
  have paid : Integrable L p.μ := Peel.paid _ _ _ _
  have unif (i : Fin ((B+1)^n)) :
      (Digit.flat ((B+1)^n)).real {i} = (Fintype.card (Fin ((B+1)^n)):ℝ)⁻¹ :=
    by rw [Fintype.card_fin,Weight.rate]
  have h := Peel.resample (μ := p.μ) (R := R) U unif
    (Refresh.right (Ribbon.refresh _ (indices_inj n)) ν)
    (mp.integrable_comp_of_integrable paid)
    (mp.quasiMeasurePreserving.ae (Report.live p.μ R))
    (ae_of_all _ (fun z => inject d b a n z.1 z.2))
  rw [Fintype.card_fin,Nat.cast_pow,Real.log_pow,
    ←integral_map mp.measurable.aemeasurable (show AEStronglyMeasurable (Report.info p.μ R)
      ((ν.prod μ).map U) from by rw [mp.map_eq]; exact (Report.info_m _ _).aestronglyMeasurable),
    mp.map_eq,div_le_iff₀ log_two_pos,mul_comm (n:ℝ)] at h
  exact h

end CutOverlaps.History.Junction.Opposite
end

/-! The rotation labels are independent, even though neighboring windows share a state. For a finite set of requested labels, refreshing its earliest hidden state supplies a fresh factor 1/d. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

attribute [local instance] Digit.flat_prob
variable {d B : ℕ} [NeZero d]

def labels (x : Tape d B) : Path (Fin d) := fun i => (x i).1.1

omit [NeZero d] in
theorem labels_m : Measurable (labels (d := d) (B := B)) :=
  measurable_pi_iff.mpr fun _ => measurable_fst.comp (measurable_fst.comp (measurable_pi_apply _))

def follows (B : ℕ) (S : Finset ℤ) (v : Path (Fin d)) : Set (Tape d B) :=
  {x | ∀ i ∈ S, labels (visible x) i = v i}

theorem follows_m (B : ℕ) (S : Finset ℤ) (v : Path (Fin d)) : MeasurableSet (follows B S v) := by
  have m : Measurable (labels ∘ (visible : Tape d B → _)) :=
    labels_m.comp (visible_mp d 1 B Weight.uniform Weight.uniform).measurable
  have e : follows B S v = ⋂ i ∈ S, {x : Tape d B | labels (visible x) i = v i} := by
    ext x
    simp [follows]
  rw [e]
  exact MeasurableSet.biInter S.countable_toSet fun i _ =>
    measurableSet_eq_fun ((measurable_pi_apply _).comp m) measurable_const

theorem first_fresh (k : ℤ) (S : Finset ℤ) (lo : ∀ i ∈ S, k < i)
    (v : Path (Fin d)) (x : Tape d B) (z : Letter d B) :
    Function.update x k z ∈ follows B (insert k S) v ↔
      x ∈ follows B S v ∧ state z = v k + state (x (k+1)) := by
  have atK : labels (visible (Function.update x k z)) k = state z - state (x (k+1)) := by
    simp [labels,visible,Window.showTape,Sharp.letter,state]
  have away (i : ℤ) (hi : i ∈ S) :
      labels (visible (Function.update x k z)) i = labels (visible x) i := by
    have e := lo i hi
    simp only [labels,visible,Window.showTape,state,Function.update_of_ne
      (show i+1 ≠ k by omega),Function.update_of_ne e.ne']
  simp only [follows,mem_setOf_eq,Finset.forall_mem_insert,atK,sub_eq_iff_eq_add]
  exact ⟨fun h => ⟨fun i hi => (away i hi).symm.trans (h.2 i hi),h.1⟩,
    fun h => ⟨h.2,fun i hi => (away i hi).trans (h.1 i hi)⟩⟩

theorem fresh_mass (B : ℕ) (a : Weight) (s : Fin d) :
    site d 1 B Weight.uniform a (state ⁻¹' {s}) = (d:ℝ≥0∞)⁻¹ := by
  rw [(state_mp d 1 B Weight.uniform a).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  simp [Weight.pick,Weight.uniform,Digit.single]

theorem add_mass (B : ℕ) (a : Weight) (k : ℤ) (S : Finset ℤ) (lo : ∀ i ∈ S, k < i)
    (v : Path (Fin d)) :
    iid d B a (follows B (insert k S) v) = iid d B a (follows B S v) * (d:ℝ≥0∞)⁻¹ := by
  let μ := site d 1 B Weight.uniform a
  let X := follows B (insert k S) v
  let T := follows B S v
  let update := fun z : Tape d B × Letter d B => Function.update z.1 k z.2
  have mp : MeasurePreserving update ((iid d B a).prod μ) (iid d B a) := Refresh.update μ k
  have m := follows_m B (insert k S) v
  have eq (x : Tape d B) :
      μ (Prod.mk x ⁻¹' (update ⁻¹' X)) = T.indicator (fun _ => (d:ℝ≥0∞)⁻¹) x := by
    by_cases hit : x ∈ T
    · rw [indicator_of_mem hit]
      have e : Prod.mk x ⁻¹' (update ⁻¹' X) = state ⁻¹' {v k + state (x (k+1))} := by
        ext z
        exact (first_fresh k S lo v x z).trans (and_iff_right hit)
      rw [e]
      exact fresh_mass _ _ _
    rw [indicator_of_notMem hit]
    have e : Prod.mk x ⁻¹' (update ⁻¹' X) = ∅ := by
      ext z
      exact (first_fresh k S lo v x z).trans (by simp [show x ∉ follows B S v from hit])
    rw [e,measure_empty]
  rw [←mp.measure_preimage m.nullMeasurableSet,Measure.prod_apply (mp.measurable m)]
  refine Eq.trans (lintegral_congr_ae (ae_of_all _ eq)) ?_
  rw [lintegral_indicator (follows_m _ _ _),setLIntegral_const,mul_comm]

theorem masses (B : ℕ) (a : Weight) (S : Finset ℤ) (v : Path (Fin d)) :
    iid d B a (follows B S v) = (d:ℝ≥0∞)⁻¹ ^ S.card := by
  induction S using Finset.induction_on_min with
  | empty => simp [follows]
  | insert k S lo ih =>
    have ne : k ∉ S := fun h => lt_irrefl k (lo k h)
    rw [add_mass B a k S lo,ih,Finset.card_insert_of_notMem ne,pow_succ]

end CutOverlaps.History.Junction.Opposite
end

/-! The transverse component is an exact function of the error reports and the initial state. No additional rotation tape is part of the summary. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Frame
variable {d B : ℕ} [NeZero d]

def remove (s : Fin d) : Space d →ₗ[ℝ] Space d :=
  LinearMap.id - (EuclideanSpace.proj s).toLinearMap.smulRight (axis s)

omit [NeZero d] in
theorem remove_apply (s : Fin d) (x : Space d) :
    remove s x = x - x s • axis s := rfl

omit [NeZero d] in
theorem remove_axis (s : Fin d) : remove s (axis s) = 0 := by
  simp [remove_apply,at_axis]

def residual (s : Fin d) : Data d B → Space d
  | none => 0
  | some (p,t,z) => remove s (scalar z • (if p then axis t else -axis t))

theorem mark_exact (x : Tape d B) (i : ℕ) :
    remove (state (x 0)) (term (hints x) i (x i).2) = residual (state (x 0)) (mark i x) := by
  by_cases e : (x i).1.2.1 = 0
  · have t : target (hints x) i = state (x 0) := by simp [target,hints,state,e]
    rw [mark,if_pos e,term,t,residual]
    split <;> simp [remove_axis]
  rw [mark,if_neg e]
  rfl

def base (b : 0 < B) (n : ℕ) (x : Tape d B) :=
  points (family d b).f (chunk n (visible x)) 0

def side {n : ℕ} (s : Fin d) (u : Fin n → Data d B) :=
  ∑ i : Fin n, ratio B ^ i.val • residual s (u i)

theorem side_exact (b : 0 < B) (n : ℕ) (x : Tape d B) :
    remove (state (x 0)) (base b n x) =
      side (state (x 0)) (fun i : Fin n => mark i.val x) := by
  rw [base,expansion,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,mark_exact]

def mainCoord (b : 0 < B) (n : ℕ) (x : Tape d B) : ℝ := base b n x (state (x 0))

theorem base_m (b : 0 < B) (n : ℕ) : Measurable (base (d := d) b n) := by
  have m : Measurable (visible : Tape d B → _) := (visible_mp d 1 B Weight.uniform Weight.uniform).measurable
  intro D _
  exact m (chunk_m n (fun w => points (family d b).f w 0 ∈ D))

theorem coord_m (b : 0 < B) (n : ℕ) : Measurable (mainCoord (d := d) b n) := by
  have f : Measurable (fun x : Tape d B => state (x 0)) :=
    (measurable_of_countable state).comp (measurable_pi_apply _)
  have m : Measurable (fun z : Fin d × Space d => z.2 z.1) :=
    measurable_from_prod_countable_right (fun s => (EuclideanSpace.proj (𝕜 := ℝ) s).measurable)
  exact m.comp (f.prodMk (base_m b n))

theorem rebuild (b : 0 < B) (n : ℕ) (x : Tape d B) :
    base b n x = side (state (x 0)) (fun i : Fin n => mark i.val x) +
      mainCoord b n x • axis (state (x 0)) := by
  rw [←side_exact,remove_apply,mainCoord,sub_add_cancel]

end CutOverlaps.History.Junction.Opposite
end

/-! Aggregate all exceptional sites, charging their true information without assuming any independence among the transported signs. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

variable {d B : ℕ} [NeZero d] {a : Weight} {δ : ℝ}

abbrev Entry (d B n : ℕ) := Fin d × (Fin n → Data d B)

def roll (d B n : ℕ) [NeZero d] : Report (Tape d B) (Fin n → Data d B) :=
  Report.point (measurable_pi_iff.mpr fun i => mark_m i.val)

def register (d B n : ℕ) [NeZero d] : Report (Tape d B) (Entry d B n) :=
  (first d 1 B).pair (roll d B n)

theorem Cheap.roll_price (h : Cheap d B a δ) (n : ℕ) :
    Report.H (iid d B a) (roll d B n) * Real.log 2 ≤ n * δ := by
  let μ := iid d B a
  induction n with
  | zero =>
    have z := (Report.uniform μ (roll d B 0)).2
    simpa [μ] using mul_le_mul_of_nonneg_right z log_two_pos.le
  | succ n ih =>
    have pair := Report.combined (Report.uniform μ (roll d B n)).1
      (Report.uniform μ (notice d B n)).1
    have bound := (Report.finer (Y := roll d B (n+1)) pair.1 (ae_of_all _ fun x =>
      ae_of_all _ fun y e => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact congrArg Prod.snd e
        exact congrFun (congrArg Prod.fst e) j)).2
    have h' := mul_le_mul_of_nonneg_right (bound.trans pair.2) log_two_pos.le
    rw [add_mul] at h'
    rw [Nat.cast_succ,add_mul,one_mul]
    exact h'.trans (add_le_add ih (h n))

theorem Cheap.register_price (h : Cheap d B a δ) (n : ℕ) :
    Report.H (iid d B a) (register d B n) * Real.log 2 ≤ Real.log d + n * δ := by
  let μ := iid d B a
  have init := Report.uniform μ (first d 1 B)
  have u := (Report.combined init.1 (Report.uniform μ (roll d B n)).1).2
  have g := mul_le_mul_of_nonneg_right
    (u.trans (add_le_add_left init.2 _)) log_two_pos.le
  rw [Fintype.card_fin,add_mul,div_mul_cancel₀ _ log_two_pos.ne'] at g
  exact g.trans (add_le_add le_rfl (h.roll_price n))

end CutOverlaps.History.Junction.Opposite
end

/-! The signed rotations have only two invariant subspaces. The full digit rate excludes the bottom one. The simple choice M=3 works in the plane. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Sharp.Frame Module Similarities

def Large (d B : ℕ) : Prop := (d:ℝ) < Real.log (B+1:ℕ) / exponent B

theorem large (d : ℕ) : Large d (2^d) := by
  let B := 2^d
  have b : 0 < B := by unfold B; positivity
  have a : (1:ℝ)/2 ≤ ratio B := by
    rw [ratio,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [show (1:ℝ) ≤ B from by exact_mod_cast b]
  have cap : exponent B ≤ Real.log 2 := by
    have u := Real.log_le_log (by norm_num : 0 < (1:ℝ)/2) a
    rw [one_div,Real.log_inv] at u
    exact neg_le.mp u
  change (d:ℝ) < Real.log (B+1:ℕ) / exponent B
  rw [lt_div_iff₀ (exponent_pos b)]
  calc
    _ ≤ d * Real.log 2 := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg d)
    _ = Real.log B := by rw [show B = 2^d from rfl,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    _ < _ := Real.log_lt_log (Nat.cast_pos.mpr b) (Nat.cast_lt.mpr (Nat.lt_succ_self B))

theorem plane_large : Large 2 2 := by
  rw [Large,lt_div_iff₀ (exponent_pos (by decide : 0 < 2)),exponent,ratio]
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
  rw [Real.log_pow,Nat.cast_ofNat] at h
  linarith

variable {d B : ℕ} [NeZero d] (hd : 2 ≤ d) (b : 0 < B) (a : Weight)

theorem rate : Real.log (B+1:ℕ) ≤ (maps d b).speed (law d B a) ⊥ := by
  have e := Cost.ambient (full d 1 B Weight.uniform a) (spans d b) (state_count _ _).1
  exact Peel.lower (carrier d b a) (Cost.stable_bot e) (fun n _ => finite_lower d b a n)

include hd

theorem ordinary (big : Large d B) :
    Cost.B (law d B a) (maps d b) = finrank ℝ (Space d) := by
  have e := Cost.ambient (full d 1 B Weight.uniform a) (spans d b) (state_count _ _).1
  apply le_antisymm (Cost.capped e)
  obtain ⟨V,_,stable,price⟩ := (Cost.ordinary e).1
  rw [←price]
  have fix : Fixed V := by
    intro s x hx
    have t : direction ((family d b).f ((s,0,0),0)) V = V := stable.2 _
    rw [←t,SimInput.rotation]
    exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩
  rcases irreducible hd V fix with h | h
  · subst V
    change _ ≤ dimension (⊥ : Submodule ℝ (Space d)) - dimension (⊥ : Submodule ℝ (Space d)) +
      (maps d b).speed (law d B a) ⊥ / Trip.chi (law d B a) (maps d b).ρ
    rw [chi,sub_self,zero_add,finrank_euclideanSpace_fin]
    exact big.le.trans (div_le_div_of_nonneg_right (rate b a) (exponent_pos b).le)
  subst V
  simp [Cost.top_rate e,dimension]

theorem valid (big : Large d B) : Candidate (family d b) (law d B a) :=
  ⟨distinct hd b,spans d b,full _ _ _ _ _,ordinary hd b a big⟩

end CutOverlaps.History.Junction.Opposite
end

/-! The actual rotation labels have the two-sided product law. Every finite prescription of rotation letters has probability d to the minus cardinality. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

attribute [local instance] Digit.flat_prob
variable {d B : ℕ} [NeZero d]

theorem uniforms (d B : ℕ) [NeZero d] (a : Weight) :
    MeasurePreserving labels (law d B a).μ (Line.independent (Digit.flat d)) := by
  refine ⟨labels_m,?_⟩
  have mp := visible_mp d 1 B Weight.uniform a
  change (source d 1 B Weight.uniform a).μ.map labels = _
  rw [←mp.map_eq,Measure.map_map labels_m mp.measurable]
  refine ((Measure.isProjectiveLimit_infinitePi (fun _ : ℤ => Digit.flat d)).unique ?_).symm
  intro S
  apply Measure.ext_of_singleton
  intro w
  let v : Path (Fin d) := fun i => if hi : i ∈ S then w ⟨i,hi⟩ else 0
  have eq : (labels ∘ (visible : Tape d B → _)) ⁻¹' (S.restrict ⁻¹' {w}) = follows B S v := by
    ext x
    change S.restrict (labels (visible x)) = w ↔ ∀ i ∈ S, labels (visible x) i = v i
    constructor
    · intro e i hi
      simpa only [v,dif_pos hi] using congrFun e ⟨i,hi⟩
    intro e
    funext i
    simpa only [v,dif_pos i.property] using e i i.property
  rw [Measure.map_apply S.measurable_restrict (measurableSet_singleton _),
    Measure.map_apply (labels_m.comp mp.measurable)
      (S.measurable_restrict (measurableSet_singleton _)),eq,masses,Measure.pi_singleton]
  simp [Digit.single]

theorem rotation_name (b : 0 < B) (x : Tape d B) (i : ℤ) :
    (family d b).U (x i) = turn (labels x i) := rfl

theorem rotation_words (hd : 2 ≤ d) (b : 0 < B) (a : Weight)
    (S : Finset ℤ) (v : Path (Fin d)) :
    (law d B a).μ {x | ∀ i ∈ S, (family d b).U (x i) = turn (v i)} =
      (d:ℝ≥0∞)⁻¹ ^ S.card := by
  have eq : {x | ∀ i ∈ S, (family d b).U (x i) = turn (v i)} =
      labels ⁻¹' ((S : Set ℤ).pi (fun i => {v i})) := by
    ext x
    simp only [mem_setOf_eq,rotation_name,(turn_inj hd).eq_iff]
    rfl
  rw [eq,(uniforms d B a).measure_preimage (MeasurableSet.pi S.countable_toSet
    (fun i _ => measurableSet_singleton _)).nullMeasurableSet,Line.independent,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [Digit.single]

end CutOverlaps.History.Junction.Opposite
end

/-! Charge the exceptional list and only one ordinary mesh coordinate. The remaining tail is uniformly bounded at the contraction scale. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Frame
variable {d B : ℕ} [NeZero d] {a : Weight} {δ R : ℝ}

theorem factor (b : 0 < B) (w : List (Letter d B)) :
    Trip.factor (family d b).r w = ratio B ^ w.length := by
  induction w with
  | nil => simp [Trip.factor]
  | cons u w ih =>
    rw [List.length_cons,pow_succ',←ih]
    rfl

variable (b : 0 < B) (h : ∀ x, ‖(family d b).Y x‖ ≤ R)

include h in
theorem tail (x : Tape d B) (n : ℕ) :
    dist ((family d b).Y (visible x)) (base b n x) ≤ R * Real.exp (-(n * exponent B)) := by
  rw [base,(family d b).coded.iterate (visible x) n,(family d b).word_dist,dist_zero_right,
    factor,length_chunk,exp_scale b,mul_comm R]
  exact mul_le_mul_of_nonneg_left (h _) (pow_nonneg (ratio_pos b).le n)

include h in
theorem coord_bound (pR : 0 ≤ R) (n : ℕ) (x : Tape d B) :
    ‖mainCoord b n x‖ ≤ 2 * R := by
  have u := tail b h x n
  rw [dist_comm] at u
  have q : 0 ≤ n * exponent B := mul_nonneg (Nat.cast_nonneg _) (exponent_pos b).le
  have lim := mul_le_of_le_one_right pR (Real.exp_le_one_iff.mpr (neg_nonpos.mpr q))
  apply (PiLp.norm_apply_le (base b n x) (state (x 0))).trans
  have e := dist_triangle (base b n x) ((family d b).Y (visible x)) 0
  rw [dist_zero_right,dist_zero_right] at e
  rw [two_mul]
  exact e.trans (add_le_add (u.trans lim) (h _))

abbrev Summary (d B n : ℕ) := Entry d B n × Mesh.Index ℝ

def pack (d : ℕ) [NeZero d] (b : 0 < B) (n : ℕ) (t : ℝ) :
    Report (Tape d B) (Summary d B n) :=
  (register d B n).pair (Mesh.read (coord_m b n) t)

include h in
theorem coord_price (pR : 0 ≤ R) (a : Weight) (n : ℕ) {t : ℝ} (pt : 0 ≤ t) :
    Report.FiniteCost (iid d B a) (Mesh.read (coord_m b n) t) ∧
    Report.H (iid d B a) (Mesh.read (coord_m b n) t) * Real.log 2 ≤
      Mesh.overhead ℝ (2*R) + t := by
  let μ := iid d B a
  let ν := μ.map (mainCoord b n)
  have mp : MeasurePreserving (mainCoord b n) μ ν := ⟨coord_m b n,rfl⟩
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mp.measurable.aemeasurable
  have ae : ∀ᵐ y ∂ν, ‖y‖ ≤ 2*R :=
    (ae_map_iff mp.measurable.aemeasurable (measurableSet_le measurable_norm
      measurable_const)).mpr (ae_of_all _ (coord_bound b h pR n))
  obtain ⟨paid,c⟩ := Mesh.grid_bound (by positivity) ae t
  refine ⟨Report.cost_pull mp paid,?_⟩
  rw [Mesh.H,←Report.h_pull mp,Module.finrank_self,Nat.cast_one,one_mul,max_eq_left pt] at c
  exact c

include h in
theorem pack_price (pR : 0 ≤ R) (tiny : Cheap d B a δ) (n : ℕ) {t : ℝ} (pt : 0 ≤ t) :
    Report.FiniteCost (iid d B a) (pack d b n t) ∧
    Report.H (iid d B a) (pack d b n t) * Real.log 2 ≤
      Real.log d + n * δ + (Mesh.overhead ℝ (2*R) + t) := by
  have cost := coord_price b h pR a n pt
  have both := Report.combined (Report.uniform (iid d B a) (register d B n)).1 cost.1
  refine ⟨both.1,(mul_le_mul_of_nonneg_right both.2 log_two_pos.le).trans ?_⟩
  rw [add_mul]
  exact add_le_add (tiny.register_price n) cost.2

end CutOverlaps.History.Junction.Opposite
end

/-! The reconstructed position and tail give a grid entropy upper bound uniform in scale. Exact dimensionality converts this into the required dimension estimate. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Frame
variable {d B : ℕ} [NeZero d] {a : Weight} {δ R : ℝ}

def predict {n : ℕ} (t : ℝ) (y : Summary d B n) : Space d :=
  side y.1.1 y.1.2 + (Mesh.center (E := ℝ) t y.2) • axis y.1.1

theorem accuracy (b : 0 < B) (h : ∀ x, ‖(family d b).Y x‖ ≤ R)
    (x : Tape d B) (n : ℕ) :
    dist ((family d b).Y (visible x)) (predict (n*exponent B) (pack d b n (n*exponent B) x)) ≤
      (R + Mesh.width ℝ) * Real.exp (-(n*exponent B)) := by
  set t := n * exponent B
  rw [add_mul]
  refine (dist_triangle _ _ _).trans (add_le_add (tail b h x n) ?_)
  change dist (base b n x) (side (state (x 0)) (fun i : Fin n => mark i.val x) +
      Mesh.center (E := ℝ) t (Mesh.key t (mainCoord b n x)) • axis (state (x 0))) ≤ _
  rw [rebuild,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,axis_norm,mul_one,
    ←dist_eq_norm]
  exact Mesh.close t _

theorem output (d : ℕ) [NeZero d] (b : 0 < B) (a : Weight) :
    MeasurePreserving ((family d b).Y ∘ visible) (iid d B a)
      ((maps d b).measure (law d B a)) :=
  (MeasurePreserving.mk (family d b).measurable rfl).comp (visible_mp _ _ _ _ _)

theorem grid (b : 0 < B) (tiny : Cheap d B a δ) :
    ∃ L : ℝ, ∀ n : ℕ,
      Mesh.H ((maps d b).measure (law d B a)) (n * exponent B) ≤
        L + n * (exponent B + δ) := by
  obtain ⟨R,pR,hR⟩ := (family d b).bounded
  let W := R + Mesh.width ℝ
  have pW : 0 ≤ W := add_nonneg pR.le (Mesh.width_pos _).le
  refine ⟨Real.log d + Mesh.overhead ℝ (2*R) + Mesh.overhead (Space d) W,?_⟩
  intro n
  let t := n * exponent B
  have pt : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) (exponent_pos b).le
  have mp := output d b a
  have price := pack_price b hR pR.le tiny n pt
  have z := (Mesh.predicted (t := t) mp.measurable pW price.1 (predict t)
    (fun _ => 0) (fun _ => le_rfl) (integrable_const _) (ae_of_all _ (fun x => by
      rw [Real.exp_zero,mul_one]
      exact accuracy b hR x n))).2
  rw [Mesh.H,←Report.h_pull mp]
  rw [integral_zero,mul_zero,add_zero] at z
  refine z.trans ((add_le_add_left price.2 _).trans ?_)
  unfold t
  exact le_of_eq (by ring)

theorem upper (b : 0 < B) (tiny : Cheap d B a δ)
    (exactDim : Ball.Hausdorff ((maps d b).measure (law d B a)) (Cost.actual (law d B a) (maps d b))) :
    Cost.actual (law d B a) (maps d b) ≤ 1 + δ / exponent B := by
  have e := exponent_pos b
  obtain ⟨L,hL⟩ := grid b tiny
  obtain ⟨R,pR,h⟩ := (family d b).bounded
  have bd : ∀ᵐ y ∂(maps d b).measure (law d B a), ‖y‖ ≤ R :=
    (ae_map_iff (maps d b).measurable.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ h)
  have bounded : Mesh.Bounded ((maps d b).measure (law d B a)) R := ⟨pR.le,bd⟩
  have t := tendsto_natCast_atTop_atTop.atTop_mul_const e
  have u := (Mesh.entropy_rate bounded exactDim.pointwise).comp t
  have v := ((tendsto_const_nhds (x := L)).div_atTop t).add
    (tendsto_const_nhds (x := (1:ℝ) + δ / exponent B))
  rw [zero_add] at v
  apply le_of_tendsto_of_tendsto u v
  filter_upwards [eventually_gt_atTop 0] with n pn
  have nr : 0 < (n:ℝ) := Nat.cast_pos.mpr pn
  refine (div_le_div_of_nonneg_right (hL n) (mul_pos nr e).le).trans_eq ?_
  dsimp only
  field_simp

end CutOverlaps.History.Junction.Opposite
end

/-! Combine the common-state cost bound and the one-dimensional mesh estimate. The dimension theorem is applied to each actual input and stationary law. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

open Sharp.Frame
variable {d B : ℕ} [NeZero d]

theorem regular (d B : ℕ) [NeZero d] (a : Weight) : (law d B a).active.Finite :=
  (state_count _ _).1

theorem dominated (d B : ℕ) [NeZero d] (a : Weight) : Ceiling (law d B a) d :=
  uniform_ceiling le_rfl a

theorem complete (d : ℕ) : Complete (Space d) := by
  intro A _ _ _ _ g p _ _ _
  exact g.compatible p

theorem one (hd : 2 ≤ d) (b : 0 < B) (big : Large d B) (a : Weight) :
    1 ≤ Cost.actual (law d B a) (maps d b) := by
  have h := (valid hd b a big).lower (complete d) (regular d B a) (dominated d B a).count
  have pos : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  rwa [finrank_euclideanSpace_fin,div_self pos.ne',Nat.ceil_one,Nat.cast_one] at h

def process (d B : ℕ) [NeZero d] (n : ℕ) := law d B (Weight.rare n)

theorem exact_measure (d : ℕ) [NeZero d] (b : 0 < B) (a : Weight) :
    Ball.Hausdorff ((maps d b).measure (law d B a)) (Cost.actual (law d B a) (maps d b)) :=
  ((family d b).compatible (law d B a)).exact

theorem limit (hd : 2 ≤ d) (b : 0 < B) (big : Large d B) :
    Tendsto (fun n => Cost.actual (process d B n) (maps d b)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall (fun n =>
    h.trans_le (one hd b big (Weight.rare n))),?_⟩
  intro y hy
  have e := exponent_pos b
  have pos : 0 < ((y-1)/2) * exponent B := mul_pos (by linarith) e
  filter_upwards [cheap d B pos] with n hn
  have h := upper b hn (exact_measure d b _)
  rw [mul_div_cancel_right₀ _ e.ne'] at h
  exact h.trans_lt (by linarith)

theorem series (hd : 2 ≤ d) (b : 0 < B) (big : Large d B) :
    Series (family d b) (process d B) 1 := by
  refine ⟨fun n => valid hd b (Weight.rare n) big,
    fun n => one_dependent _ _ _ _ _,fun n => regular d B _,?_,
    fun n => exact_measure _ _ _,limit hd b big⟩
  intro n
  have v := valid hd b (Weight.rare n) big
  rw [←v.ordinary]
  exact Cost.ordinary (Cost.ambient v.full v.spans (regular d B _))

theorem late (hd : 2 ≤ d) (b : 0 < B) (big : Large d B) :
    ∀ᶠ n in atTop, let p := process d B n
      p.active.ncard = d ∧ Separation p.pair (p.pair.fst.prod p.pair.snd) d ∧
        Separation p.μ (joint p.μ 0) d := by
  filter_upwards [(limit hd b big).eventually (gt_mem_nhds (one_lt_two (α := ℝ)))] with n hn
  exact opposite (valid hd b (Weight.rare n) big) (complete _) hd (regular d B _)
    (dominated d B _) hn

end CutOverlaps.History.Junction.Opposite
end

/-! Proposition sim:ac-opposite. A fixed finite family works all along the sequence. Take B=2 (M=3) in the plane. The maps have distinct labels with the positive digit list allowed in the proposition. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Opposite
open Sharp Tail

attribute [local instance] Digit.flat_prob
variable {d B : ℕ} [NeZero d]

structure Witness (d : ℕ) [NeZero d] {B : ℕ} (b : 0 < B)
    (p : Law (Letter d B)) (ε : ℝ) : Prop where
  dependent : OneDependent p
  positive : Cost.Full p
  iid_labels : MeasurePreserving labels p.μ (Line.independent (Digit.flat d))
  rotation : ∀ (S : Finset ℤ) (v : Path (Fin d)),
    p.μ {x | ∀ i ∈ S, (family d b).U (x i) = turn (v i)} = (d:ℝ≥0∞)⁻¹ ^ S.card
  states : p.active.ncard = d
  split : Separation p.pair (p.pair.fst.prod p.pair.snd) d
  path : Separation p.μ (joint p.μ 0) d
  score : Cost.B p (maps d b) = (d:ℝ)
  exact : Ball.Hausdorff ((maps d b).measure p) (Cost.actual p (maps d b))
  first : 1 ≤ Cost.actual p (maps d b)
  near : Cost.actual p (maps d b) < 1 + ε
  drop : Cost.actual p (maps d b) < d

structure Construction (d : ℕ) [NeZero d] {B : ℕ} (b : 0 < B) : Prop where
  inject : Function.Injective (family d b).f
  spans : Cost.Spans (family d b)
  range_eq : range (family d b).U = range (turn (d := d))
  rotation_inj : Function.Injective (turn (d := d))
  finite : Finite (Subgroup.closure (range (family d b).U))
  irreducible : ∀ V : Submodule ℝ (Space d),
    (∀ u, ∀ x ∈ V, (family d b).U u x ∈ V) → V = ⊥ ∨ V = ⊤
  series : Series (family d b) (process d B) 1
  eventually : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, Witness d b (process d B m) ε
  exists_law : ∀ ε : ℝ, 0 < ε → ∃ p, Witness d b p ε

theorem witnesses (hd : 2 ≤ d) (b : 0 < B) (big : Large d B) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ m in atTop, Witness d b (process d B m) ε := by
  have h := series hd b big
  have gt : (1:ℝ) < d := by exact_mod_cast hd
  filter_upwards [late hd b big,h.limit.eventually (gt_mem_nhds (by linarith : 1 < 1+ε)),
    h.limit.eventually (gt_mem_nhds gt)] with m sep close drop
  refine ⟨h.independent m,(h.valid m).full,uniforms d B _,rotation_words hd b _,
    sep.1,sep.2.1,sep.2.2,?_,h.exact m,one hd b big _,close,drop⟩
  simpa only [finrank_euclideanSpace_fin] using (h.valid m).ordinary

theorem construct (hd : 2 ≤ d) (b : 0 < B) (big : Large d B) : Construction d b := by
  refine ⟨distinct hd b,spans d b,rotation_range d b,turn_inj hd,?_,?_,series hd b big,
    witnesses hd b big,fun ε pos => ?_⟩
  · rw [rotation_range]
    exact finite d
  · exact fun V h => irreducible hd V (fun s => h ((s,0,0),0))
  obtain ⟨m,hm⟩ := (witnesses hd b big ε pos).exists
  exact ⟨process d B m,hm⟩

theorem result (d : ℕ) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ (B : ℕ) (b : 0 < B), Construction d b := by
  letI : NeZero d := ⟨by omega⟩
  exact ⟨2^d,by positivity,construct hd _ (large d)⟩

theorem planar :
    Construction 2 (by decide : 0 < 2) ∧
    range (family 2 (by decide : 0 < 2)).U = {1,quarter} ∧
    ∀ x : Space 2, quarter x 0 = -x 1 ∧ quarter x 1 = x 0 :=
  ⟨construct le_rfl _ plane_large,(rotation_range _ _).trans quarter_range,quarter_apply⟩

end CutOverlaps.History.Junction.Opposite
end
