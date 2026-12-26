import CutOverlaps.JunctionPointwise
import CutOverlaps.JunctionStates
import CutOverlaps.MeasureDimension

/-! Countable descriptions in bits. The prediction may concern a
finer report than the desired output, and only positive rows matter. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

theorem bits_le {a b : ℝ} (ha : 0 < a) (le : a ≤ b) : bits b ≤ bits a :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ha le)) log_two_pos.le

theorem bits_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bits (a*b) = bits a + bits b := by
  rw [bits,bits,bits,Real.log_mul ha.ne' hb.ne']
  ring

theorem witness [IsFiniteMeasure μ] {i : I} (h : 0 < mass μ X i)
    {P : Ω → Prop} (ae : ∀ᵐ x ∂μ, P x) : ∃ x, X x = i ∧ P x := by
  by_contra! bad
  exact h.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    (measure_mono_null (fun x hx => bad x hx) (ae_iff.mp ae)))

variable [Countable I] [IsProbabilityMeasure μ]

theorem predict {q : I → ℝ} (nnq : ∀ i, 0 ≤ q i) (sumq : HasSum q 1)
    {f : Ω → ℝ} (it : Integrable f μ)
    (eq : ∀ᵐ x ∂μ, 0 < q (X x) ∧ bits (q (X x)) = f x) :
    FiniteCost μ X ∧ H μ X ≤ ∫ x, f x ∂μ := by
  have fe : (fun x => bits (q (X x))) =ᵐ[μ] f := eq.mono fun _ hx => hx.2
  have ip : Integrable (fun x => bits (q (X x))) μ := it.congr fe.symm
  have sp := X.sum (g := fun i => bits (q i)) ip
  have m := total μ X
  have d := sp.add ((sumq.sub m).div_const (Real.log 2))
  have le (i : I) : mass μ X i * bits (mass μ X i) ≤
      mass μ X i * bits (q i) + (q i - mass μ X i) / Real.log 2 := by
    have pos : 0 < mass μ X i → 0 < q i := by
      intro h
      obtain ⟨x,rfl,hx⟩ := witness h eq
      exact hx.1
    simpa [bits] using gibbs_atom (nn μ X i)
      (show mass μ X i ≤ 1 from measureReal_le_one) (nnq i) pos
  have sum := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (nn μ X i) (bits_nn μ X i)) le d.summable
  have cost : FiniteCost μ X := X.int_of_sum (bits_nn μ X) sum
  refine ⟨cost,?_⟩
  have price := X.sum (g := fun i => bits (mass μ X i)) cost
  have r := hasSum_le le price d
  simp only [sub_self,zero_div,add_zero] at r
  exact r.trans_eq (integral_congr_ae fe)

theorem uniform [Fintype I] [Nonempty I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Report Ω I) :
    FiniteCost μ X ∧ H μ X ≤ Real.log (Fintype.card I) / Real.log 2 := by
  let b := (Fintype.card I:ℝ)
  have bp : 0 < b := by unfold b; positivity
  have m : HasSum (fun _ : I => b⁻¹) 1 := by
    convert hasSum_fintype (fun _ : I => b⁻¹) using 1
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_inv_cancel₀ bp.ne').symm
  have g := predict (X := X) (μ := μ) (fun _ => (inv_pos.mpr bp).le) m
    (integrable_const (bits b⁻¹)) (Eventually.of_forall fun _ => ⟨inv_pos.mpr bp,rfl⟩)
  simpa [bits,b] using g

variable [Countable J]

theorem combined (x : FiniteCost μ X) (y : FiniteCost μ Y) :
    FiniteCost μ (X.pair Y) ∧ H μ (X.pair Y) ≤ H μ X + H μ Y := by
  let q := fun i : I × J => mass μ X i.1 * mass μ Y i.2
  have sq : Summable q := (total μ X).summable.mul_of_nonneg
    (total μ Y).summable (nn μ X) (nn μ Y)
  have totalq : HasSum q 1 := by
    convert sq.hasSum using 1
    rw [sq.tsum_prod]
    simp only [q,tsum_mul_left,(total μ Y).tsum_eq,mul_one,(total μ X).tsum_eq]
  have it : Integrable (fun u => info μ X u + info μ Y u) μ := Integrable.add x y
  have eq : ∀ᵐ u ∂μ, 0 < q (X.pair Y u) ∧
      bits (q (X.pair Y u)) = info μ X u + info μ Y u := by
    filter_upwards [live μ X,live μ Y] with u a b
    exact ⟨mul_pos a b,bits_mul a b⟩
  have r := predict (X := X.pair Y) (μ := μ) (fun _ =>
    mul_nonneg (nn μ X _) (nn μ Y _)) totalq it eq
  rwa [integral_add x y] at r

theorem finer (c : FiniteCost μ X)
    (e : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, X y = X x → Y y = Y x) :
    FiniteCost μ Y ∧ H μ Y ≤ H μ X := by
  have le : ∀ᵐ x ∂μ, info μ Y x ≤ info μ X x := by
    filter_upwards [e,live μ X] with x eq h
    exact bits_le h (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae eq))
  have i : FiniteCost μ Y := Integrable.mono_nonneg c (info_m μ Y).aestronglyMeasurable
    (Eventually.of_forall fun _ => bits_nn μ Y _) le
  exact ⟨i,integral_mono_ae i c le⟩

end Report

end CutOverlaps.History.Junction
end

/-! The only two measure identities needed to recombine countably
many states. The same identities hold after any measurable observation. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density

variable {Ω X Z I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : I → Measure X} {D : ℝ}

structure Cover (μ : Measure X) (ν : I → Measure X) : Prop where
  dominated : ∀ i, ν i ≪ μ
  together : ∀ (P : X → Prop), MeasurableSet {x | P x} →
    (∀ i, ∀ᵐ x ∂ν i, P x) → ∀ᵐ x ∂μ, P x

theorem Cover.map (h : Cover μ ν) {f : X → Z} (m : Measurable f) :
    Cover (μ.map f) (fun i => (ν i).map f) := by
  refine ⟨fun i => (h.dominated i).map m,?_⟩
  intro P mp H
  exact (ae_map_iff m.aemeasurable mp).mpr
    (h.together _ (m mp) fun i => ae_of_ae_map m.aemeasurable (H i))

theorem states (p : Law Ω) :
    Cover p.μ (fun i : p.active => p.atState i.val) := by
  refine ⟨fun _ => ProbabilityTheory.cond_absolutelyContinuous,?_⟩
  intro P _ H
  have e := ae_all_iff.mpr fun i : p.active => (p.at_iff i.val).mp (H i)
  filter_upwards [e,p.active_ae] with x hx ok using hx ⟨p.state x,ok⟩ rfl

end Density

end CutOverlaps.History.Junction
end

/-! Recovering reverse domination on the path from the split law. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open CommonStates.Process

def sew (u : Stream A × Stream A) : Path A := fun j =>
  if j < 0 then u.1 (-j-1).toNat else u.2 j.toNat

theorem sew_m : Measurable (sew (A := A)) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases hj : j < 0
  · simp only [sew,if_pos hj]
    exact (measurable_pi_apply _).comp measurable_fst
  simp only [sew,if_neg hj]
  exact (measurable_pi_apply _).comp measurable_snd

omit [MeasurableSpace A] in
theorem cut_sew (u : Stream A × Stream A) : cut 0 (sew u) = u := by
  apply Prod.ext
  · funext i
    change sew u (-↑i - 1) = _
    rw [sew,if_pos (by omega),show (-(-(i:ℤ)-1)-1).toNat = i by omega]
  funext i
  change sew u ((0:ℕ) + ↑i) = _
  simp [sew]

omit [MeasurableSpace A] in
theorem sew_of (x y : Path A) : sew (past x,future y) = splice 0 (x,y) := by
  funext j
  by_cases h : j < 0
  · rw [sew,if_pos h]
    change x (-↑((-j-1).toNat)-1) = _
    rw [show -↑((-j-1).toNat)-1 = j by omega,splice,if_pos h]
  rw [sew,if_neg h]
  change future y j.toNat = _
  rw [future_at,Int.toNat_of_nonneg (by omega),splice,if_neg h]

omit [MeasurableSpace A] in
theorem sew_cut (x : Path A) : sew (cut 0 x) = x := by
  change sew (past x,future x) = _
  rw [sew_of]
  ext j
  simp [splice]

theorem ac_of_pair {μ : Measure (Path A)} [IsProbabilityMeasure μ]
    (h : μ.map (cut 0) ≪ (μ.map (cut 0)).fst.prod (μ.map (cut 0)).snd) :
    μ ≪ joint μ 0 := by
  have mass : (μ.map (cut 0)).fst.prod (μ.map (cut 0)).snd =
      (μ.prod μ).map (Prod.map past future) := by
    rw [← Measure.map_prod_map μ μ past_m future_m,Measure.fst,Measure.snd,
      Measure.map_map measurable_fst (m_cut _),Measure.map_map measurable_snd (m_cut _)]
    rfl
  rw [mass] at h
  have ac := h.map sew_m
  have left : (sew ∘ cut 0 : Path A → Path A) = id := funext sew_cut
  have right : (sew ∘ Prod.map past future : Path A × Path A → Path A) = splice 0 :=
    funext fun _ => sew_of _ _
  rwa [Measure.map_map sew_m (m_cut _),Measure.map_map sew_m (past_m.prodMap future_m),
    left,right,Measure.map_id] at ac

end CutOverlaps.History.Junction
end

/-! Integration over the observed conditional rows. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

theorem invariant : (K.row ∘ₘ μ) = μ := by
  ext A mA
  have h := K.total (measurable_const.indicator mA : Measurable (A.indicator
    (fun _ => (1:ℝ≥0∞))))
  rw [Measure.bind_apply mA (Kernel.aemeasurable _)]
  change (∫⁻ y, K.row y A ∂μ) = _
  simp only [lintegral_indicator mA,setLIntegral_const,one_mul] at h
  exact h

theorem row_ae {P : Ω → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂K.row x, P y :=
  Measure.ae_ae_of_ae_comp (by rwa [K.invariant])

theorem recover {P : Ω → Prop} (hm : MeasurableSet {x | P x})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂K.row x, P y) : ∀ᵐ x ∂μ, P x := by
  have b := Measure.ae_comp_of_ae_ae hm h
  rwa [K.invariant] at b

theorem total_event {A : Set Ω} (m : MeasurableSet A) :
    μ A = ∫⁻ x, K.row x A ∂μ := by
  have e : (K.row ∘ₘ μ) A = ∫⁻ x, K.row x A ∂μ :=
    Measure.bind_apply m (Kernel.aemeasurable _)
  rwa [K.invariant] at e

theorem aggregate {u v : Ω → ℝ} (mu : Measurable u) (mv : Measurable v)
    (nu : ∀ x, 0 ≤ u x) (nv : ∀ x, 0 ≤ v x) (iv : Integrable v μ)
    (h : ∀ᵐ x ∂μ, Integrable u (K.row x) ∧ Integrable v (K.row x) ∧
        (∫ y, u y ∂K.row x) ≤ ∫ y, v y ∂K.row x) :
    Integrable u μ ∧ (∫ x, u x ∂μ) ≤ ∫ x, v x ∂μ := by
  have h1 : 0 ≤ᶠ[ae μ] u := Eventually.of_forall nu
  have h2 : 0 ≤ᶠ[ae μ] v := Eventually.of_forall nv
  have f2 := (hasFiniteIntegral_iff_ofReal h2).mp iv.hasFiniteIntegral
  have le : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (v x) ∂μ := by
    rw [←K.total mu.ennreal_ofReal,←K.total mv.ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [h] with x hx
    have e := ENNReal.ofReal_le_ofReal hx.2.2
    rw [ofReal_integral_eq_lintegral_ofReal hx.1 (Eventually.of_forall nu),
      ofReal_integral_eq_lintegral_ofReal hx.2.1 (Eventually.of_forall nv)] at e
    exact e
  refine ⟨⟨mu.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h1).mpr
    (le.trans_lt f2)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h1 mu.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h2 mv.aestronglyMeasurable]
  exact ENNReal.toReal_mono f2.ne le

theorem row_int {u : Ω → ℝ} (mu : Measurable u) (nu : ∀ x, 0 ≤ u x)
    (it : Integrable u μ) : ∀ᵐ x ∂μ, Integrable u (K.row x) := by
  have b := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall nu)).mp it.hasFiniteIntegral
  rw [←K.total mu.ennreal_ofReal] at b
  filter_upwards [ae_lt_top (mu.ennreal_ofReal.lintegral_kernel (κ := K.row)) b.ne]
    with x hx
  exact ⟨mu.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall nu)).mpr hx⟩

end Conditional

end CutOverlaps.History.Junction
end

/-! Updating by a countable observation. The arguments concern
actual fibres and do not require a measurable inverse chart. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable [IsProbabilityMeasure μ] (L : Conditional μ V)

theorem event {A B : Set Ω} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (refines : ∀ x y, V x = V y → U x = U y)
    (known : ∀ x y, V x = V y → (x ∈ A ↔ y ∈ A)) :
    ∀ᵐ x ∂μ, K.row x (A ∩ B) = ∫⁻ y in A, L.row y B ∂K.row x := by
  let a : Ω → ℝ≥0∞ := A.indicator (fun _ => 1)
  let b : Ω → ℝ≥0∞ := B.indicator (fun _ => 1)
  have ma' : Measurable a := measurable_const.indicator ma
  have mb' : Measurable b := measurable_const.indicator mb
  have h : ∀ x y, V x = V y → a x = a y := by
    intro x y e
    simp only [a,Set.indicator_apply,known x y e]
  have eq : (fun x => a x * b x) = (A ∩ B).indicator (fun _ => 1) := by
    ext x
    by_cases h : x ∈ A <;> by_cases k : x ∈ B <;>
      simp [a,b,h,k]
  have eb : L.avg b = fun y => L.row y B := by
    funext y
    exact lintegral_indicator_one mb
  have right : (fun x => a x * L.avg b x) = A.indicator (fun x => L.row x B) := by
    funext x
    by_cases h : x ∈ A <;> simp [a,h,eb]
  have e := K.tower L refines ma' mb' h
  rw [eq,right] at e
  filter_upwards [e] with x hx
  rw [avg,avg,lintegral_indicator ma] at hx
  exact (lintegral_indicator_one (ma.inter mb)).symm.trans hx

end Conditional

end CutOverlaps.History.Junction
end

/-! Pointwise convergence for nonnegative integrable functions
with no uniform upper bound. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

open Drift
namespace Average
variable {T : Ω → Ω} {f : Ω → ℝ} [IsProbabilityMeasure μ]

theorem point (erg : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂μ, Tendsto (fun n => avg T f n x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let a := ∫ y, f y ∂μ
  have small := ae_all_iff.mpr fun k : ℕ => lower erg mf it nn
    (show a - 1/((k:ℝ)+1) < a from sub_lt_self _ (by positivity))
  have large := ae_all_iff.mpr fun k : ℕ => point_upper erg mf it nn
    (show a < a + 1/((k:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
  filter_upwards [small,large] with x hx hy
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
      (sub_pos.mpr h)).exists
    exact (hx k).mono fun _ hn => (lt_sub_comm.mpr hk).trans_le hn
  intro b h
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (sub_pos.mpr h)).exists
  have h' : a + 1/((k:ℝ)+1) < b := (add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hk)
  filter_upwards [hy k,eventually_gt_atTop 0] with n hn pn
  exact (div_le_iff₀ (Nat.cast_pos.mpr pn)).mpr (hn.trans_eq (mul_comm _ _)) |>.trans_lt h'

end Average

end CutOverlaps.History.Junction
end

/-! Upper envelopes for arrays of measurable errors. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

open Drift
namespace Average
variable {T : Ω → Ω} {f : Ω → ℝ} [IsProbabilityMeasure μ]

variable {g : ℕ → Ω → ℝ}

def envelope (g : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) := ⨆ n, |g (k+n) x|

omit [MeasurableSpace Ω] in
theorem envelope_nn (g : ℕ → Ω → ℝ) (k : ℕ) (x : Ω) : 0 ≤ envelope g k x :=
  Real.iSup_nonneg fun _ => abs_nonneg _

omit [MeasurableSpace Ω] in
theorem envelope_le {x : Ω} {v : ℝ} (h : ∀ n, |g n x| ≤ v) (k : ℕ) :
    envelope g k x ≤ v := ciSup_le fun _ => h _

omit [MeasurableSpace Ω] in
theorem envelope_ge {x : Ω} {v : ℝ} (h : ∀ n, |g n x| ≤ v) {n k : ℕ} (le : k ≤ n) :
    |g n x| ≤ envelope g k x := by
  have b : BddAbove (range fun m => |g (k+m) x|) := ⟨v,by rintro _ ⟨_,rfl⟩; exact h _⟩
  simpa only [Nat.add_sub_of_le le] using le_ciSup b (n-k)

theorem envelope_m (m : ∀ n, Measurable (g n)) (k : ℕ) : Measurable (envelope g k) :=
  Measurable.iSup fun _ => (m _).norm

omit [IsProbabilityMeasure μ] in
theorem envelope_int (m : ∀ n, Measurable (g n)) (it : Integrable f μ)
    (b : ∀ᵐ x ∂μ, ∀ n, |g n x| ≤ f x) (k : ℕ) : Integrable (envelope g k) μ :=
  it.mono_nonneg (envelope_m m k).aestronglyMeasurable
    (Eventually.of_forall (envelope_nn g k)) (b.mono fun _ h => envelope_le h _)

omit [MeasurableSpace Ω] in
theorem vanish {x : Ω} (l : Tendsto (fun n => g n x) atTop (𝓝 0)) :
    Tendsto (fun k => envelope g k x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (envelope_nn g _ _),?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_zero_iff_abs_tendsto_zero _ |>.mp l).eventually_lt_const (half_pos ha))
  filter_upwards [eventually_ge_atTop k] with n hn
  exact lt_of_le_of_lt (ciSup_le fun i => (hk (n+i) (by omega)).le) (half_lt_self ha)

omit [IsProbabilityMeasure μ] in
theorem upper_small (m : ∀ n, Measurable (g n)) (it : Integrable f μ)
    (b : ∀ᵐ x ∂μ, ∀ n, |g n x| ≤ f x)
    (l : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, envelope g k x ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0:ℝ))
    f (fun k => (envelope_m m k).aestronglyMeasurable) it (fun k => b.mono fun x hx =>
      by rw [Real.norm_eq_abs,abs_of_nonneg (envelope_nn g k x)]; exact envelope_le hx k)
    (l.mono fun _ h => vanish h)
  simpa only [integral_zero] using h

end Average

end CutOverlaps.History.Junction
end

/-! Transfer the pointwise exponent to an explicitly measurable
countable-scale predicate. This permits the use of disintegration. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {x : X}
    {ν μ : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℝ}

open Phase

theorem dyadic_of_exponent (s : x ∈ μ.support)
    (h : Exponent (fun r => μ.real (ball x r)) D) : Ball.Dyadic μ D x := by
  refine ⟨fun n => support_open s _ (period_pos n),?_⟩
  have rad : Tendsto period atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Ball.periods_zero,Eventually.of_forall period_pos⟩
  have lim := (show Tendsto _ _ _ from h).comp rad
  simpa only [Function.comp_def,Ball.ratio_logs,period,Angles.bits_tolerance] using lim

variable [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]

theorem dyadic_transfer (ac : ν ≪ μ) (e : Ball.Exact ν D) :
    ∀ᵐ x ∂ν, Ball.Dyadic μ D x := by
  filter_upwards [transfer ac e,
    ac.ae_le (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)]
    with x hx s using dyadic_of_exponent s hx

omit [IsFiniteMeasure μ] [HasBesicovitchCovering X] in
theorem complete (μ : Measure X) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, Ball.Dyadic μ D x) : Ball.Hausdorff μ D := by
  obtain ⟨x,hx⟩ := h.exists
  refine Ball.hausdorff μ (ge_of_tendsto hx.2 (Eventually.of_forall fun n => ?_)) h
  exact div_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hx.1 n).le measureReal_le_one))
    log_two_pos.le) (Nat.cast_nonneg _)

end Density

end CutOverlaps.History.Junction
end

/-! The expected likelihood ratio of a subprobability description
is at most one. In particular the conditioning label may have infinite
entropy. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction

variable {Ω Δ I J K : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}

namespace Report
variable {X : Report Ω I} {Y : Report Ω J} {Z : Report Ω K}

variable [Countable I] [IsProbabilityMeasure μ]

def ratio (μ : Measure Ω) (X : Report Ω I) (q : I → ℝ) (x : Ω) :=
  q (X x) / mass μ X (X x)

theorem ratio_estimate (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I)
    {q : I → ℝ} (nq : ∀ i, 0 ≤ q i) (sq : Summable q) (b : ℝ) (tq : ∑' i, q i ≤ b) :
    Integrable (ratio μ X q) μ ∧ (∫ x, ratio μ X q x ∂μ) ≤ b := by
  let g := fun i => q i / mass μ X i
  have nonneg : ∀ i, 0 ≤ g i := fun i => div_nonneg (nq i) (nn μ X i)
  have le (i : I) : mass μ X i * g i ≤ q i := by
    by_cases e : mass μ X i = 0
    · rw [e,zero_mul]
      exact nq i
    exact (mul_div_cancel₀ _ e).le
  have s := Summable.of_nonneg_of_le (fun i => mul_nonneg (nn μ X i) (nonneg i)) le sq
  have it := X.int_of_sum nonneg s
  refine ⟨it,?_⟩
  exact (hasSum_le le (X.sum (g := g) it) sq.hasSum).trans tq

omit [IsProbabilityMeasure μ] [Countable I] in
theorem compare {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    bits r ≤ bits q + (q/r-1)/Real.log 2 := by
  have e := Real.log_le_sub_one_of_pos (div_pos hq hr)
  rw [Real.log_div hq.ne' hr.ne'] at e
  rw [bits,bits,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos.le

variable [Countable J]

def conditionalInfo (μ : Measure Ω) (X : Report Ω I) (Y : Report Ω J) (x : Ω) :=
  info μ (X.pair Y) x - info μ Y x

def given (μ : Measure Ω) (X : Report Ω I) (Y : Report Ω J) :=
  ∫ x, conditionalInfo μ X Y x ∂μ

theorem conditional_nn (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I)
    (Y : Report Ω J) : ∀ᵐ x ∂μ, 0 ≤ conditionalInfo μ X Y x := by
  filter_upwards [live μ (X.pair Y)] with x h
  refine sub_nonneg.mpr (bits_le h (measureReal_mono ?_))
  intro y e
  exact congrArg Prod.snd e

theorem conditional_cost (Y : Report Ω J) (fi : FiniteCost μ X) :
    Integrable (conditionalInfo μ X Y) μ ∧ given μ X Y ≤ H μ X := by
  let q := fun i : I × J => mass μ X i.1 * mass μ Y i.2
  have sq : Summable q := (total μ X).summable.mul_of_nonneg
    (total μ Y).summable (nn μ X) (nn μ Y)
  have totalq : ∑' i, q i ≤ 1 := by
    rw [sq.tsum_prod]
    simp only [q,tsum_mul_left,(total μ Y).tsum_eq,mul_one,(total μ X).tsum_eq,le_refl]
  obtain ⟨it,bound⟩ := ratio_estimate μ (X.pair Y)
    (fun i => mul_nonneg (nn μ X i.1) (nn μ Y i.2)) sq 1 totalq
  let g := fun x => info μ X x + (ratio μ (X.pair Y) q x - 1)/Real.log 2
  have ig : Integrable g μ := Integrable.add fi ((it.sub (integrable_const _)).div_const _)
  have le : ∀ᵐ x ∂μ, conditionalInfo μ X Y x ≤ g x := by
    filter_upwards [live μ X,live μ Y,live μ (X.pair Y)] with x a b c
    have l := compare c (mul_pos a b)
    rw [bits_mul a b] at l
    rw [add_right_comm] at l
    exact sub_le_iff_le_add.mpr l
  have cp := ig.mono_nonneg ((info_m μ (X.pair Y)).sub
    (info_m μ Y)).aestronglyMeasurable (conditional_nn _ _ _) le
  refine ⟨cp,(integral_mono_ae cp ig le).trans ?_⟩
  unfold g
  have it' : Integrable (ratio μ (X.pair Y) q) μ := it
  have i' : Integrable (fun x => (ratio μ (X.pair Y) q x - 1)/Real.log 2) μ :=
    (it'.sub (integrable_const _)).div_const _
  rw [integral_add fi i',integral_div,integral_sub it' (integrable_const _),
    integral_const,probReal_univ,one_smul]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr bound) log_two_pos.le)

end Report

end CutOverlaps.History.Junction
end

/-! Conditional information is integrable and bounded in mean by
the unconditional information, also for countable alphabets. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable {I : Type*} [Countable I] (R : Report Ω I)

def probability (x : Ω) := K.row x (R.fibre (R x))

def surprise (x : Ω) := bits (K.probability R x).toReal

def entropy := ∫ x, K.surprise R x ∂μ

theorem select_m {F : I → Ω → Z} (m : ∀ i, Measurable (F i)) :
    Measurable (fun x => F (R x) x) := by
  intro B mB
  have e : (fun x => F (R x) x) ⁻¹' B = ⋃ i, R.fibre i ∩ F i ⁻¹' B := by
    ext x
    simp [Report.fibre]
  rw [e]
  exact MeasurableSet.iUnion fun i => (R.fibre_m _).inter (m _ mB)

theorem probability_m : Measurable (K.probability R) :=
  select_m R (fun i => K.row.measurable_coe (R.fibre_m i))

theorem surprise_m : Measurable (K.surprise R) :=
  ((K.probability_m R).ennreal_toReal.log.neg).div_const _

omit [Countable I] in
theorem surprise_nn (x : Ω) : 0 ≤ K.surprise R x :=
  Report.bits_nn (K.row x) R _

theorem positive : ∀ᵐ x ∂μ, 0 < (K.probability R x).toReal := by
  apply K.recover (measurableSet_lt measurable_const (K.probability_m R).ennreal_toReal)
  filter_upwards [K.fibre] with x hx
  filter_upwards [hx,Report.live (K.row x) R] with y he hy
  rwa [probability,K.fixed he]

variable [IsProbabilityMeasure μ]

theorem cost (c : Report.FiniteCost μ R) :
    Integrable (K.surprise R) μ ∧ K.entropy R ≤ Report.H μ R := by
  have nn (x : Ω) : 0 ≤ Report.info μ R x := Report.bits_nn μ R _
  refine K.aggregate (K.surprise_m R) (Report.info_m μ R) (K.surprise_nn R) nn c ?_
  filter_upwards [K.row_int (Report.info_m μ R) nn c,K.fibre,K.row_ae (Report.live μ R)]
    with x it here hx
  have a : K.surprise R =ᵐ[K.row x] Report.info (K.row x) R := by
    filter_upwards [here] with y hy
    unfold surprise probability
    rw [K.fixed hy]
    rfl
  have h := Report.predict (μ := K.row x) (X := R) (Report.nn μ R) (Report.total μ R) it
    (hx.mono fun _ e => ⟨e,rfl⟩)
  exact ⟨Integrable.congr h.1 a.symm,it,(integral_congr_ae a).trans_le h.2⟩

end Conditional

end CutOverlaps.History.Junction
end

/-! For each sample, the law restricted to its observed symbol
is its probability times the next conditional law. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable [IsProbabilityMeasure μ] (L : Conditional μ V)

theorem update [MeasurableSpace.CountablyGenerated Ω]
    {I : Type*} [Countable I] {a : Ω → I}
    (ma : ∀ i, MeasurableSet {x | a x = i})
    (refines : ∀ x y, V x = V y ↔ U x = U y ∧ a x = a y) :
    ∀ᵐ x ∂μ, (K.row x).restrict {y | a y = a x} =
      K.row x {y | a y = a x} • L.row x := by
  apply together
  intro B mB
  have e := ae_all_iff.mpr fun i => K.event L (ma i) mB
    (fun x y h => ((refines x y).mp h).1)
    (fun x y h => by simp only [mem_setOf_eq,((refines x y).mp h).2])
  filter_upwards [e,K.fibre] with x hx good
  let A := {y | a y = a x}
  have c : ∀ᵐ y ∂(K.row x).restrict A, L.row y = L.row x :=
    (ae_restrict_iff' (ma (a x))).mpr (good.mono fun y h hy =>
      L.fixed ((refines y x).mpr ⟨h,hy⟩))
  have d : (∫⁻ y in A, L.row y B ∂K.row x) = ∫⁻ _ in A, L.row x B ∂K.row x :=
    lintegral_congr_ae (c.mono fun _ h => congrArg (fun ξ : Measure Ω => ξ B) h)
  rw [Measure.restrict_apply mB,inter_comm,hx,d,setLIntegral_const,
    Measure.smul_apply,smul_eq_mul,mul_comm]

variable [MeasurableSpace.CountablyGenerated Z]

theorem density {F : Ω → Z} (m : Measurable F) {A : Set Ω} (ma : MeasurableSet A)
    (refines : ∀ x y, V x = V y → U x = U y ∧ F x = F y)
    (q : Ω → Z → ℝ≥0∞) (mq : ∀ x, Measurable (q x))
    (value : ∀ x y, U y = U x → L.row y A = q x (F y)) :
    ∀ᵐ x ∂μ, ((K.row x).restrict A).map F = ((K.row x).map F).withDensity (q x) := by
  apply together
  intro B mB
  have e := K.event L (m mB) ma (fun x y h => (refines x y h).1)
    (fun x y h => by simp only [mem_preimage,(refines x y h).2])
  filter_upwards [e,K.fibre] with x hx good
  rw [Measure.map_apply m mB,Measure.restrict_apply (m mB),hx,
    withDensity_apply _ mB,←lintegral_indicator mB,lintegral_map ((mq x).indicator mB) m,
    ←lintegral_indicator (m mB)]
  apply lintegral_congr_ae
  filter_upwards [good] with y h
  by_cases hy : F y ∈ B <;> simp [hy,value x y h]

end Conditional

end CutOverlaps.History.Junction
end
