import CutOverlaps.AtlasObservation
import CutOverlaps.DecoderPrice
import CutOverlaps.PlaceSelectMeshFinal

/-! Exceptional readings with vanishing rather than fixed flag cost. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {B : Set X}

def fee (x : ℝ) := x * bits x + (1-x)*bits (1-x)

theorem fee_eq (mB : MeasurableSet B) :
    entropy μ univ (flag B mB) (blank X) = fee (μ.real Bᶜ) := by
  have h : μ.real B = 1-μ.real Bᶜ := by
    rw [measureReal_compl mB,probReal_univ,sub_sub_cancel]
  rw [entropy,setIntegral_univ,
    ←integral_add_compl mB (score_integrable μ univ (flag B mB) (blank X))]
  have left : (∫ x in B, score μ univ (flag B mB) (blank X) x ∂μ) =
      μ.real B * bits (μ.real B) := by
    rw [←smul_eq_mul,←setIntegral_const]
    refine setIntegral_congr_fun mB fun x hx => ?_
    simp [score,pointCost,pair_unit,flag,hx,bits]
  have right : (∫ x in Bᶜ, score μ univ (flag B mB) (blank X) x ∂μ) =
      μ.real Bᶜ * bits (μ.real Bᶜ) := by
    rw [←smul_eq_mul,←setIntegral_const]
    refine setIntegral_congr_fun mB.compl fun x hx => ?_
    have out : x ∉ B := hx
    simp [score,pointCost,pair_unit,flag,out,bits]
  rw [left,right,h,add_comm]
  rfl

theorem small_reading (mB : MeasurableSet B) {P Q : Cells X} {q : ℕ}
    (hq : 0 < q) (full : Lists P Q q)
    (decode_on : ∀ x ∈ B, B ∩ Q.atPoint x ⊆ P.atPoint x) :
    entropy μ univ P Q ≤ fee (μ.real Bᶜ) + μ.real Bᶜ * bits (1/q) := by
  have rule : Decoder B ∅ P Q :=
    ⟨fun _ h => False.elim h.2,fun x h => decode_on x h.1⟩
  have zero := decode μ mB MeasurableSet.empty rule
  rw [inter_empty] at zero
  have free : entropy μ B P Q = 0 := zero.trans (by simp [entropy])
  have r := Cells.reveal μ mB P Q (Q.pair P) (Q.fst P) (Q.snd P)
  have upper := (entropy_mono μ MeasurableSet.univ (flag B mB)
    (show Q.refines (blank X) by intro x; rw [blank_at]; exact subset_univ _)).trans_eq
      (fee_eq μ mB)
  have nn := entropy_nonneg μ MeasurableSet.univ (flag B mB) (Q.pair P)
  linarith only [r,free,full.price μ hq mB.compl,upper,nn]

theorem fee_small {τ : ℝ} (pt : 0 < τ) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 ≤ x → x ≤ δ → fee x + x*M ≤ τ := by
  have c : Continuous (fun x => x * bits x) := by
    simp only [bits,←mul_div_assoc,mul_neg]
    exact Real.continuous_mul_log.neg.div_const _
  have f : Continuous (fun x => fee x + x*M) :=
    (c.add (c.comp (continuous_const.sub continuous_id))).add (continuous_id.mul_const _)
  have e : ∀ᶠ x in 𝓝 (0:ℝ), fee x + x*M < τ :=
    (f.tendsto (0:ℝ)).eventually_lt_const (by simpa [fee,bits])
  obtain ⟨δ,pδ,d⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨δ/2,half_pos pδ,fun x px hx => le_of_lt (d ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg px]
  exact hx.trans_lt (half_lt_self pδ)

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! A finite Borel observation can be read with vanishing cost at sufficiently small diameter. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {X Z : Type*} [MeasurableSpace X] [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : CutOverlaps.Observation X Z)

theorem approximate (R : Cells Z) {τ : ℝ} (pt : 0 < τ) :
    ∃ r : ℝ, 0 < r ∧ ∀ P : Cells X, (∀ x y, y ∈ P.atPoint x →
      dist (Y.value x) (Y.value y) < r) →
      entropy μ univ (Y.read R) P ≤ τ := by
  obtain ⟨δ,pδ,small⟩ := fee_small pt (bits (1/((R.parts.card+1:ℕ):ℝ)))
  obtain ⟨B,mB,pay,r,pr,read⟩ := trim_reading (μ.map Y.value) R pδ
  let E := Y.value ⁻¹' B
  have e : MeasurableSet E := mB.preimage Y.measurable
  have minor : μ.real Eᶜ ≤ δ := by
    unfold E
    rw [←preimage_compl,measureReal_def,←Measure.map_apply Y.measurable mB.compl]
    exact pay
  refine ⟨r,pr,?_⟩
  intro P all
  refine (small_reading μ e (Nat.succ_pos _) (reading_list Y R P) ?_).trans
    (small _ measureReal_nonneg minor)
  rintro x hx y ⟨hy,same⟩
  exact read _ hx _ hy (all x y same)

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Uniform translations on the unit interval. Bound a boundary strip at a fixed point without a grid nonconcentration assumption. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

def axis : Measure ℝ := volume.restrict (Icc 0 1)

instance axis_prob : IsProbabilityMeasure axis := by
  refine ⟨?_⟩
  simp [axis,Real.volume_Icc]

def stripAt (k : ℕ) (t : ℝ) := {θ : ℝ | Phase.near k t θ (radius k)}

theorem strip_measurable (k : ℕ) (t : ℝ) : MeasurableSet (stripAt k t) := by
  have eq : stripAt k t = Phase.strip id k t (radius k) := by
    ext θ
    simp only [stripAt,Phase.strip,Phase.near,id_eq,mem_setOf_eq,add_comm t θ]
  rw [eq]
  exact Phase.measurable_strip measurable_id _ _ _

private theorem axis_interval (t r : ℝ) (pr : 0 ≤ r) :
    axis.real (Icc (t-r) (t+r)) ≤ 2*r := by
  rw [measureReal_def,axis,Measure.restrict_apply measurableSet_Icc]
  refine (measureReal_mono (μ:=volume) Set.inter_subset_left
    (show volume (Icc (t-r) (t+r)) ≠ ∞ by rw [Real.volume_Icc]; finiteness)).trans ?_
  rw [Real.volume_real_Icc]
  exact max_le (by linarith) (by positivity)

theorem strip_small {k : ℕ} (hk : 4 ≤ k) (t : ℝ) :
    axis.real (stripAt k t) ≤ 1/(k:ℝ) := by
  let a : ℤ := ⌊t / period k⌋
  let N : ℕ := 2^k
  let S := Finset.Icc (a-1) (a+N+2)
  let J := fun z : ℤ => Icc (z*period k-t-radius k) (z*period k-t+radius k)
  have pk : 0 < k := by omega
  have p := period_pos k
  have inv : (N:ℝ)*period k = 1 := by
    simp only [N,Nat.cast_pow,Nat.cast_ofNat,period,tolerance_nat,one_div,inv_pow]
    exact mul_inv_cancel₀ (by positivity)
  have inside : stripAt k t ∩ Icc 0 1 ⊆ ⋃ z ∈ S, J z := by
    rintro θ ⟨⟨z,h⟩,pθ,sθ⟩
    obtain ⟨l,r⟩ := abs_le.mp h
    have lo : (a:ℝ)*period k ≤ t := (le_div_iff₀ p).mp (Int.floor_le _)
    have hi : t < ((a:ℝ)+1)*period k := (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
    have zlo : (a:ℝ)-1 ≤ z := by
      apply le_of_mul_le_mul_right _ p
      linarith only [lo,pθ,r,radius_le k]
    have zhi : (z:ℝ) ≤ (a:ℝ)+N+2 := by
      apply le_of_mul_le_mul_right _ p
      linarith only [hi,sθ,l,radius_le k,inv]
    have mem : z ∈ S := Finset.mem_Icc.mpr ⟨by exact_mod_cast zlo,by exact_mod_cast zhi⟩
    exact mem_iUnion₂.mpr ⟨z,mem,⟨by linarith only [l],by linarith only [r]⟩⟩
  have full : axis.real (stripAt k t) = axis.real (stripAt k t ∩ Icc 0 1) := by
    simp only [measureReal_def,axis,Measure.restrict_apply (strip_measurable k t),
      Measure.restrict_apply ((strip_measurable k t).inter measurableSet_Icc),
      inter_assoc,inter_self]
  have card : S.card ≤ 2*N := by
    have h : 4 ≤ N := (by omega : 4 ≤ 4*k).trans (fourfold hk)
    rw [show S = Finset.Icc (a-1) (a+N+2) from rfl,Int.card_Icc]
    omega
  rw [full]
  refine (measureReal_mono inside (measure_ne_top axis _)).trans ((measureReal_biUnion_finset_le S J).trans ?_)
  refine (Finset.sum_le_sum (s:=S) (fun z _ => axis_interval
    (z*period k-t) _ (radius_pos pk).le)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hs : (S.card:ℝ) ≤ 2*N := by exact_mod_cast card
  refine (mul_le_mul_of_nonneg_right hs (mul_nonneg (by norm_num) (radius_pos pk).le)).trans ?_
  have pos : 0 < (k:ℝ) := by positivity
  rw [radius]
  field_simp
  linarith only [inv]

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The concrete two-coordinate uniform translation and its boundary estimate. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

def asComplex (t : ℝ × ℝ) : ℂ := t.1 + t.2 * Complex.I

theorem make_measurable : Measurable asComplex := by
  unfold asComplex
  fun_prop

/-- A single independent uniform translation shared by all grid levels. -/
def square : Measure ℂ := (axis.prod axis).map asComplex

instance square_prob : IsProbabilityMeasure square :=
  Measure.isProbabilityMeasure_map make_measurable.aemeasurable

def component (j : Bool) (o : ℂ) := cond j o.im o.re

theorem square_coord (j : Bool) : MeasurePreserving (component j) square axis := by
  have measurable : Measurable (component j) := by
    cases j
    · exact Complex.measurable_re
    exact Complex.measurable_im
  refine ⟨measurable,?_⟩
  rw [square,Measure.map_map measurable make_measurable]
  cases j
  · have y : component false ∘ asComplex = Prod.fst := by
      ext t
      simp [component,asComplex]
    rw [y,Measure.map_fst_prod,measure_univ,one_smul]
  have y : component true ∘ asComplex = Prod.snd := by
    ext t
    simp [component,asComplex]
  rw [y,Measure.map_snd_prod,measure_univ,one_smul]

def crossing (v : ℕ) (t : Bool → ℝ) := ⋃ j, component j ⁻¹' stripAt v (t j)

theorem crossing_small {v : ℕ} (hv : 4 ≤ v) (t : Bool → ℝ) :
    square.real (crossing v t) ≤ 2/(v:ℝ) := by
  refine (measureReal_iUnion_fintype_le (μ:=square)
    (fun j => component j ⁻¹' stripAt v (t j))).trans ?_
  have each (j : Bool) :
      square.real (component j ⁻¹' stripAt v (t j)) ≤ 1/(v:ℝ) :=
    ((square_coord j).measureReal_preimage (strip_measurable v (t j)).nullMeasurableSet).trans_le
      (strip_small hv _)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]; push_cast; ring)

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Average information lost near translated grid boundaries by integrating first in the translation. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

def boundary (v : ℕ) : Set (ℂ × Path q.R) :=
  {u | u.2 ∈ edge (coordinates q p u.1).value v 0 (radius v)}

def loss (v : ℕ) (o : ℂ) :=
  q.paths.real (edge (coordinates q p o).value v 0 (radius v))

theorem boundary_measurable (v : ℕ) : MeasurableSet (boundary q p v) := by
  let g := fun (j : Bool) (u : ℂ × Path q.R) =>
    (q.code p).value u.2 j + component j u.1
  have eq : boundary q p v = ⋃ j, Phase.strip (g j) v 0 (radius v) := by
    ext u
    simp only [boundary,edge,mem_setOf_eq,mem_iUnion,coordinates,g,component,Phase.strip]
  rw [eq]
  refine MeasurableSet.iUnion fun j => Phase.measurable_strip ?_ _ _ _
  exact (((q.code p).measurable j).comp measurable_snd).add
    ((square_coord j).measurable.comp measurable_fst)

theorem loss_integrable (v : ℕ) : Integrable (loss q p v) square := by
  have m : Measurable (loss q p v) :=
    (measurable_measure_prodMk_left (ν:=q.paths) (boundary_measurable q p v)).ennreal_toReal
  refine (integrable_const 1).mono' m.aestronglyMeasurable ?_
  filter_upwards with o
  unfold loss
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem loss_bound {v : ℕ} (hv : 4 ≤ v) :
    (∫ o, loss q p v o ∂square) ≤ 2/(v:ℝ) := by
  let S := boundary q p v
  let f := S.indicator (fun _ => (1:ℝ))
  have ms := boundary_measurable q p v
  have mf : Integrable f (square.prod q.paths) := (integrable_const _).indicator ms
  have left (o) : (∫ x, f (o,x) ∂q.paths) = loss q p v o := by
    exact integral_indicator_one (ms.preimage (measurable_const.prodMk measurable_id))
  have right (x) : (∫ o, f (o,x) ∂square) ≤ 2/(v:ℝ) := by
    have eq : (fun o => f (o,x)) =
        (crossing v ((q.code p).value x)).indicator (fun _ => (1:ℝ)) := by
      funext o
      simp only [f,Set.indicator,S,boundary,mem_setOf_eq,edge,coordinates,
        Phase.strip,mem_iUnion,crossing,mem_preimage,stripAt,component,Phase.near,add_zero]
      split_ifs <;> rfl
    have measurable : MeasurableSet (crossing v ((q.code p).value x)) :=
      MeasurableSet.iUnion fun j => (square_coord j).measurable (strip_measurable v _)
    rw [eq]
    exact (integral_indicator_one (μ:=square) measurable).trans_le (crossing_small hv _)
  simp_rw [←left]
  rw [←integral_prod f mf,integral_prod_symm f mf]
  have bound := integral_mono mf.integral_prod_right (integrable_const _) right
  simpa only [integral_const,probReal_univ,one_smul] using bound

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The mutual information of the first whole record, with the independently translated observation revealed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

omit [Fintype A] in
theorem record (q : Pack A) : CutOverlaps.words q.R 1 = symbol id := by
  apply Cells.ext
  intro x
  ext y
  change block 0 1 y = block 0 1 x ↔ y 0 = x 0
  constructor
  · intro e
    simpa only [block,Fin.val_zero,Nat.cast_zero,add_zero] using congrFun e 0
  intro h
  funext j
  rw [show j = 0 from Subsingleton.elim _ _]
  simpa only [block,Fin.val_zero,Nat.cast_zero,add_zero] using h

def translatedInfo (v : ℕ) (o : ℂ) :=
  Dictionary.price q.ν id - posterior q p id v o

def profile (v : ℝ) := ∫ o, translatedInfo q p ⌊v⌋₊ o ∂square

theorem translated_info (v : ℕ) (o : ℂ) :
    translatedInfo q p v o = q.singleInfo (translated q p v o) := by
  rw [Pack.singleInfo,cmi,pair_unit,record,translatedInfo,posterior,Pack.paths,
    symbol_price]

theorem location_info (v : ℕ) :
    q.info p v = Dictionary.price q.ν id - FromLeft q p id v := by
  rw [Pack.info,Pack.singleInfo,cmi,pair_unit,record,FromLeft,Pack.paths,symbol_price]

theorem info_integrable (v : ℕ) : Integrable (translatedInfo q p v) square :=
  (integrable_const _).sub (posterior_integrable q p id v square)

theorem info_mono (o : ℂ) : Monotone (fun v => translatedInfo q p v o) := by
  intro u v le
  exact sub_le_sub_left (entropy_mono q.paths MeasurableSet.univ (symbol id)
    (((coordinates q p o).scales 0).nested le)) _

theorem profile_mono : Monotone (profile q p) := by
  intro x y xy
  exact integral_mono (info_integrable _ _ _) (info_integrable _ _ _)
    (fun o => info_mono q p o (Nat.floor_mono xy))

theorem profile_eq (v : ℝ) :
    profile q p v = Dictionary.price q.ν id - revealed q p id ⌊v⌋₊ square := by
  unfold profile translatedInfo revealed
  rw [integral_sub (integrable_const _) (posterior_integrable _ _ _ _ _),
    integral_const,probReal_univ,one_smul]

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Compare a shifted observation with a finer fixed grid at the actual boundary loss, uniformly over packet laws. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

theorem boundary_cost {v k : ℕ} (hv : 4 ≤ v) (room : 2*v+1 ≤ k) (o : ℂ) :
    entropy q.paths univ (translated q p v o) (q.location p k) ≤
      loss q p v o * nine := by
  have small : period k ≤ radius v := by
    have h := Phase.next_small hv
    rw [Phase.finer (2*v)] at h
    exact (Jet.anti room).trans (by linarith only [h])
  have controls : (coordinates q p o).precision (q.location p k) 0 (radius v) := by
    intro x y h i
    have same := ((q.code p).cell_iff.mp h i).symm
    have zero : shift (A:=q.R) ((0:ℕ):ℤ) = id := by funext z j; simp [shift]
    simpa only [coordinates,add_sub_add_right_eq_sub,zero,id_eq] using
      ((Phase.close same).trans small)
  have b := ((coordinates q p o).safe_lists 0 controls).rare q.paths
    (count_pos Bool) ((coordinates q p o).safe_read 0 controls)
  rw [Coding.moved_zero,show shift (A:=q.R) ((0:ℕ):ℤ) = id from by
    funext x j; simp [shift],preimage_id] at b
  exact b

theorem info_compare {v k : ℕ} (hv : 4 ≤ v) (room : 2*v+1 ≤ k) (o : ℂ) :
    translatedInfo q p v o ≤ q.info p k + loss q p v o * nine := by
  have read : FromLeft q p id k ≤ posterior q p id v o + loss q p v o * nine :=
    (Shared.signal q.paths _ _ (translated q p v o)).trans
      (add_le_add (entropy_mono q.paths MeasurableSet.univ _ (snd _ _))
        (boundary_cost q p hv room o))
  rw [location_info,translatedInfo]
  linarith only [read]

theorem profile_compare {v : ℝ} {k : ℕ} (hv : 4 ≤ ⌊v⌋₊) (room : 2*⌊v⌋₊+1 ≤ k) :
    profile q p v ≤ q.info p k + 2/(⌊v⌋₊:ℝ) * nine := by
  have h := integral_mono (info_integrable q p _)
    ((integrable_const _).add ((loss_integrable q p _).mul_const nine))
    (info_compare q p hv room)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) ((loss_integrable q p _).mul_const nine),
    integral_const,probReal_univ,one_smul,integral_mul_const] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (loss_bound q p hv) nine_nonneg))

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The geometric sum only uses the upper portion of the information profile. A fixed margin remains for changes of grid. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

open Shield CollisionSum
variable {X : Type*} [Fintype X] {M : ℕ}
    (a : Target φ I M n X) {μ : X → ℝ}
    {ε ζ B h : ℝ}

set_option maxHeartbeats 600000 in
/-- Below the coarsest information argument ever used by a layer,
the information curve can be held constant. -/
theorem sharpen {j : ℕ} {b : ℝ} (live : 1 ≤ M) (hn : 0 < n)
    (pos : ∀ x, 0 < μ x) (eps : 0 < ε) (nn : 0 ≤ B)
    (margins : Scale.Margins ε j b ζ)
    (step : Scale.Step (q.track p) (a.score μ) a.classes n ε ζ (2*(B+5*nine)) (slack M n))
    (h : ℝ) (large : n ≤ h) :
    conditional μ (a.tag (depth (2*h))) id ≤
      (1+2*ε) * (q.limit p - q.track p (3*h/4)) +
        8*(B+5*nine)/(3*h^2) + ((4:ℝ)^n)⁻¹ := by
  let profile' := fun x => q.track p (max (3*h/4) x)
  have down : Monotone profile' := fun _ _ e => q.track_mono p (max_le_max le_rfl e)
  have hp : 0 < h := (Nat.cast_pos.mpr hn).trans_le large
  have locked : Scale.Step profile' (a.score μ) a.classes h ε ζ (2*(B+5*nine)) (slack M n) := by
    intro x hx
    have x0 := hp.trans_le hx
    have hz := margins.2.2.2.2
    have gap := mul_le_mul_of_nonneg_right hz.2.1.le x0.le
    have pζ := mul_nonneg hz.1.le x0.le
    have low : 3*h/4 ≤ (1-ζ)*x := by linarith only [gap,hx,x0]
    have high : 3*h/4 ≤ (2+6*ζ)*x := by linarith only [pζ,hx,x0]
    simp only [profile',max_eq_right low,max_eq_right high]
    exact step x (large.trans hx)
  have err : slack M n * (M:ℝ)^n = ((4:ℝ)^n)⁻¹ := by
    have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr live
    unfold slack
    rw [mul_pow,mul_inv,mul_assoc,inv_mul_cancel₀ (by positivity : (M:ℝ)^n ≠ 0),mul_one]
  rw [a.last]
  have charge : 0 ≤ 2*(B+5*nine) := by have := nine_nonneg; positivity
  have tail := Scale.tail hp eps margins charge (slack_nonneg M n) down
    (a.score_mono pos) (fun x => q.track_le p (max (3*h/4) x)) (fun t => Nat.cast_nonneg _)
    a.classes_bound (a.exact_score μ) locked h le_rfl
  have eq : profile' (h/2) = q.track p (3*h/4) :=
    congrArg (q.track p) (max_eq_left (by linarith only [hp] : h/2 ≤ 3*h/4))
  rw [err,eq] at tail
  exact tail.trans_eq (by ring)

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Fine grids converge to the information of the actual coded point, uniformly over all translations. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

theorem info_upper (v : ℕ) (o : ℂ) : translatedInfo q p v o ≤ q.limit p := by
  obtain ⟨R,hR⟩ := (q.model p).observation.grid_reading (q.model p).observation.on_core o.re v
  obtain ⟨S,hS⟩ := (q.model p).observation.grid_reading (q.model p).observation.on_core o.im v
  have refines : ((q.seen p).read (R.pair S)).refines (translated q p v o) := by
    intro x y h
    have a : y ∈ ((q.seen p).read R).atPoint x := h.1
    have b : y ∈ ((q.seen p).read S).atPoint x := h.2
    rw [hR,Coding.cell_iff] at a
    rw [hS,Coding.cell_iff] at b
    rw [translated,Coding.cell_iff]
    intro j
    cases j
    · simpa only [coordinates,cond_false,digit,add_zero] using a false
    simpa only [coordinates,cond_true,digit,add_zero] using b true
  have e : trivialCells q.R = blank _ := Cells.ext (fun x => (blank_at x).symm)
  rw [translated_info,Pack.singleInfo,cmi,pair_unit,Pack.limit,
    CutOverlaps.Observation.pointInfo,entropyOf,e]
  apply sub_le_sub_left
  exact ((q.seen p).alone_read (Line.bernoulli q.ν) _ (R.pair S)).trans
    (entropy_mono q.paths MeasurableSet.univ _ refines)

theorem info_lower {τ : ℝ} (pt : 0 < τ) :
    ∀ᶠ v : ℕ in atTop, ∀ o : ℂ, q.limit p - τ ≤ translatedInfo q p v o := by
  let Y := q.seen p
  let P := CutOverlaps.words q.R 1
  obtain ⟨R,hr⟩ := Y.near_cost q.paths P (trivialCells q.R) (half_pos pt)
  rw [pair_trivial] at hr
  change entropy q.paths univ P (Y.read R) < Y.alone (Line.bernoulli q.ν) P + τ/2 at hr
  obtain ⟨a,pa,read⟩ := approximate q.paths Y R (half_pos pt)
  have small : ∀ᶠ v in atTop, 4*period v < a := by
    have zero : Tendsto (fun v => 4*period v) atTop (𝓝 0) := by
      simpa only [mul_zero] using Ball.periods_zero.const_mul 4
    exact zero.eventually_lt_const pa
  filter_upwards [small] with v tiny
  intro o
  have cheap : entropy q.paths univ (Y.read R) (translated q p v o) ≤ τ/2 := by
    refine read _ ?_
    intro x y h
    rw [translated_iff] at h
    have dist := (Walk.grid_close v o h.symm).trans_lt tiny
    rw [q.value p,q.value p] at dist
    exact dist
  have ex := (Shared.signal q.paths P (translated q p v o) (Y.read R)).trans
    (add_le_add (entropy_mono q.paths MeasurableSet.univ P (snd _ _)) cheap)
  have e : trivialCells q.R = blank _ := Cells.ext (fun x => (blank_at x).symm)
  rw [translated_info,Pack.singleInfo,cmi,pair_unit,Pack.limit,
    CutOverlaps.Observation.pointInfo,entropyOf,e]
  change entropy q.paths univ P (blank _) - Y.alone (Line.bernoulli q.ν) P - τ ≤
    entropy q.paths univ P (blank _) - entropy q.paths univ P (translated q p v o)
  linarith only [ex,hr]

end Sampled
end CutOverlaps.History.Sets.Scan
end
