import CutOverlaps.JunctionWeakTail
import CutOverlaps.LineBernoulli

/-! Read a finite cyclic rank on a measurable event of arbitrary mass. Normalizing by the event probability is unnecessary, even when that probability vanishes. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Slab (μ : Measure X) (f : X → ℝ) (U : Set X) (N : ℕ) where
  label : X → Fin N
  read : Measurable label
  uniform : (μ.restrict U).map label = μ U • Digit.flat N
  value : ∀ᵐ x ∂μ.restrict U, f x = Digit.rank (label x)

namespace Slab
variable {μ : Measure X} {f : X → ℝ} {U : Set X} {N : ℕ} (s : Slab μ f U N)

def pair [NeZero N] (z : X → Fin N × Fin N) (mz : Measurable z)
    (law : (μ.restrict U).map z = μ U • (Digit.pair N).base)
    (input : ∀ᵐ x ∂μ.restrict U, f x = (Digit.pair N).k (z x)) : Slab μ f U N where
  label x := (z x).1 - (z x).2
  read := (measurable_of_countable (fun p : Fin N × Fin N => p.1-p.2)).comp mz
  uniform := by
    change (μ.restrict U).map ((fun p : Fin N × Fin N => p.1-p.2) ∘ z) = _
    rw [←Measure.map_map (measurable_of_countable
      (fun p : Fin N × Fin N => p.1-p.2)) mz,law,Measure.map_smul]
    exact congrArg (fun v => μ U • v) Digit.diff_distribution
  value := input.mono fun _ h => h.trans (Digit.pair_k _)

include s

theorem upper : ∀ᵐ x ∂μ.restrict U, f x ≤ √(N:ℝ) :=
  s.value.mono fun _ e => e.trans_le (Digit.limits _).2

theorem distribution (mf : Measurable f) (t : ℝ) :
    μ.real ({x | t < f x} ∩ U) = μ.real U * Digit.fraction N t := by
  have h := congrArg (fun v : Measure (Fin N) => v.real {i | t < Digit.rank i}) s.uniform
  dsimp only at h
  rw [measureReal_def,Measure.map_apply s.read MeasurableSet.of_discrete,
    measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul] at h
  rw [←measureReal_restrict_apply (measurableSet_lt measurable_const mf),
    ←Digit.flat_distribution]
  refine Eq.trans (measureReal_congr ?_) h
  filter_upwards [s.value] with x hx
  exact congrArg (fun a => t < a) hx

theorem input [IsProbabilityMeasure μ] (h : 0 < N) (mf : Measurable f) {t : ℝ} (ht : 0 < t) :
    t^2 * μ.real ({x | t < f x} ∩ U) ≤ Digit.c N ^ 2 := by
  rw [s.distribution mf,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (Digit.upper h t ht) measureReal_nonneg).trans
    (mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one)

theorem second [NeZero N] :
    ∫⁻ x in U, squareCost (f x) ∂μ ≤ μ U * ENNReal.ofReal (1+Real.log N) := by
  have e : ∫⁻ x in U, squareCost (f x) ∂μ =
      ∫⁻ i, squareCost (Digit.rank i) ∂(μ.restrict U).map s.label := by
    rw [lintegral_map (measurable_of_countable _) s.read]
    exact lintegral_congr_ae (s.value.mono fun _ hx => congrArg squareCost hx)
  rw [e,s.uniform,lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul_right Digit.flat_square _

end Slab

end CutOverlaps.History.Tail
end

/-! Two nested summable allocations for the example and state parameters. Both are fixed before choosing the state probabilities. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def share (j : ℕ) := (1/2 : ℝ)^j * (1/2)
def scale (n : ℕ) := 1 / (n+1:ℝ)
def allowance (n j : ℕ) := scale n * share j

theorem share_pos (j : ℕ) : 0 < share j := by unfold share; positivity
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem allowance_pos (n j : ℕ) : 0 < allowance n j := mul_pos (scale_pos n) (share_pos j)

theorem share_sum : HasSum share 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (1/2)
  norm_num at h
  exact h

theorem scale_zero : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem shrinks : Tendsto (fun n => ENNReal.ofReal (scale n)) atTop (𝓝 0) := by
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal scale_zero

theorem share_le (j : ℕ) : share j ≤ 1 :=
  (share_sum.summable.le_tsum j (fun i _ => (share_pos i).le)).trans_eq share_sum.tsum_eq

theorem allowance_le (n j : ℕ) : allowance n j ≤ scale n :=
  mul_le_of_le_one_right (scale_pos _).le (share_le j)

theorem allowance_zero (n : ℕ) : Tendsto (allowance n) atTop (𝓝 0) := by
  simpa only [mul_zero] using share_sum.summable.tendsto_atTop_zero.const_mul (scale n)

theorem share_one : ∑' j, ENNReal.ofReal (share j) = 1 := by
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => (share_pos j).le) share_sum.summable,
    share_sum.tsum_eq,ENNReal.ofReal_one]

theorem allowance_sum (n : ℕ) :
    ∑' j, ENNReal.ofReal (allowance n j) = ENNReal.ofReal (scale n) := by
  simp only [allowance,ENNReal.ofReal_mul (scale_pos _).le,
    ENNReal.tsum_mul_left,share_one,mul_one]

theorem spend_share {b : ℝ} (hb : 0 ≤ b) {f : ℕ → ℝ≥0∞}
    (h : ∀ j, f j ≤ ENNReal.ofReal (b * share j)) : ∑' j, f j ≤ ENNReal.ofReal b := by
  refine (ENNReal.tsum_le_tsum h).trans_eq ?_
  simp only [ENNReal.ofReal_mul hb,ENNReal.tsum_mul_left,share_one,mul_one]

theorem spend {n : ℕ} {f : ℕ → ℝ≥0∞}
    (h : ∀ j, f j ≤ ENNReal.ofReal (allowance n j)) : ∑' j, f j ≤ ENNReal.ofReal (scale n) :=
  (ENNReal.tsum_le_tsum h).trans_eq (allowance_sum n)

def capSize (n : ℕ) := (1/2 + 1/√(n+1:ℝ))^2 + scale n

theorem capSize_zero : Tendsto capSize atTop (𝓝 (1/4)) := by
  have h : Tendsto (fun n : ℕ => √(n+1:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp zoom_limit
  have t := (((tendsto_const_nhds (x := (1:ℝ)/2)).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)).pow 2).add scale_zero
  unfold capSize
  norm_num at t ⊢
  exact t

end CutOverlaps.History.Tail
end

/-! Resampling any selected sites from an independent tape leaves the iid law invariant. A resampling map also acts on either coordinate of a product. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
namespace Refresh
variable {ν : Measure X} {μ : Measure Y} {g : X × Y → X}

theorem left [SFinite ν] [SFinite μ] (h : MeasurePreserving g (ν.prod μ) ν)
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [SFinite τ] :
    MeasurePreserving (fun u : (X × T) × Y => (g (u.1.1,u.2),u.1.2))
      ((ν.prod τ).prod μ) (ν.prod τ) := by
  exact (h.prod (MeasurePreserving.id τ)).comp
    (((measurePreserving_prodAssoc ν μ τ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc ν τ μ)))

theorem right [SFinite ν] [SFinite μ] (h : MeasurePreserving g (ν.prod μ) ν)
    {T : Type*} [MeasurableSpace T] (τ : Measure T) [SFinite τ] :
    MeasurePreserving (fun u : (T × X) × Y => (u.1.1,g (u.1.2,u.2)))
      ((τ.prod ν).prod μ) (τ.prod ν) := by
  exact ((MeasurePreserving.id τ).prod h).comp (measurePreserving_prodAssoc τ ν μ)

def merge (U : Set ℤ) (z : Path X × Path X) : Path X :=
  fun i => if i ∈ U then z.2 i else z.1 i

theorem merge_m (U : Set ℤ) : Measurable (merge (X := X) U) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i ∈ U
  · simpa only [merge,if_pos h] using (measurable_pi_apply (X := fun _ : ℤ => X) i).comp
      (measurable_snd (α := Path X))
  simpa only [merge,if_neg h] using (measurable_pi_apply (X := fun _ : ℤ => X) i).comp
    (measurable_fst (β := Path X))

theorem merged (ν : Measure X) [IsProbabilityMeasure ν] (U : Set ℤ) :
    MeasurePreserving (merge U) ((Line.independent ν).prod (Line.independent ν))
      (Line.independent ν) := by
  refine ⟨merge_m _,Measure.eq_infinitePi (fun _ => ν) ?_⟩
  intro s t ht
  let keep := s.filter (fun i => i ∉ U)
  let replace := s.filter (fun i => ¬ i ∉ U)
  have pre : (merge (X := X) U) ⁻¹' (s : Set ℤ).pi t =
      (keep : Set ℤ).pi t ×ˢ (replace : Set ℤ).pi t := by
    ext z
    change (∀ i ∈ s, (if i ∈ U then z.2 i else z.1 i) ∈ t i) ↔
      (∀ i ∈ keep, z.1 i ∈ t i) ∧ (∀ i ∈ replace, z.2 i ∈ t i)
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hi
        simpa only [if_neg lt] using h i mem
      intro i hi
      obtain ⟨mem,ge⟩ := Finset.mem_filter.mp hi
      simpa only [if_pos (not_not.mp ge)] using h i mem
    rintro ⟨l,r⟩ i hi
    split
    · exact r i (Finset.mem_filter.mpr ⟨hi,not_not.mpr (by assumption)⟩)
    exact l i (Finset.mem_filter.mpr ⟨hi,by assumption⟩)
  rw [Measure.map_apply (merge_m _) (MeasurableSet.pi s.countable_toSet
    (fun i _ => ht i)),pre,Measure.prod_prod,Line.independent,
    Measure.infinitePi_pi _ (fun i _ => ht i),Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (fun i => i ∉ U) (fun i => ν (t i))

theorem update (ν : Measure X) [IsProbabilityMeasure ν] (i : ℤ) :
    MeasurePreserving (fun z : Path X × X => Function.update z.1 i z.2)
      ((Line.independent ν).prod ν) (Line.independent ν) := by
  have me : MeasurePreserving (fun x : Path X => x i) (Line.independent ν) ν :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ i⟩
  have m : Measurable (fun z : Path X × X => Function.update z.1 i z.2) := by
    apply measurable_pi_iff.mpr
    intro k
    by_cases e : k = i
    · subst k
      simp only [Function.update_self]
      exact measurable_snd
    simp only [Function.update_of_ne e]
    exact (measurable_pi_apply _).comp measurable_fst
  have e : (fun z : Path X × X => Function.update z.1 i z.2) ∘
      Prod.map id (fun x : Path X => x i) = merge {i} := by
    funext z k
    by_cases eq : k = i
    · subst k
      simp [merge]
    simp [merge,eq]
  refine ⟨m,?_⟩
  rw [←((MeasurePreserving.id (Line.independent ν)).prod me).map_eq,Measure.map_map m
    (((MeasurePreserving.id (Line.independent ν)).prod me).measurable),e]
  exact (merged ν _).map_eq

end Refresh

end CutOverlaps.History.Tail
end

/-! Choose a positive sequence subject simultaneously to a first-order test at each index and finitely many constraints from all earlier choices. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem thin (localTest : ℕ → ℝ → Prop) (pairTest : ℕ → ℕ → ℝ → ℝ → Prop)
    (single : ∀ i, ∀ᶠ x in 𝓝[>] (0:ℝ), localTest i x)
    (past : ∀ i j, i < j → ∀ a > 0, ∀ᶠ x in 𝓝[>] (0:ℝ), pairTest i j a x) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ (∀ i, localTest i (α i)) ∧
      ∀ i j, i < j → pairTest i j (α i) (α j) := by
  let V := {a : ℝ // 0 < a}
  have step (j : ℕ) (u : ∀ i, i < j → V) :
      ∃ x : V, localTest j x.val ∧ ∀ i (h : i < j), pairTest i j (u i h).val x.val := by
    have back : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i : Fin j, pairTest i j (u i i.isLt).val x :=
      eventually_all.mpr fun i => past i j i.isLt _ (u i i.isLt).property
    obtain ⟨x,hx,ok,prior⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
        ((single j).and back)).exists
    exact ⟨⟨x,hx⟩,ok,fun i h => prior ⟨i,h⟩⟩
  choose pick good using step
  let v (j : ℕ) := Nat.strongRec (motive := fun _ => V) pick j
  have eq (j : ℕ) : v j = pick j (fun i _ => v i) := Nat.strongRec_eq pick j
  refine ⟨fun i => (v i).val,fun i => (v i).property,?_,?_⟩
  · intro i
    dsimp only
    rw [eq i]
    exact (good i _).1
  · intro i j h
    dsimp only
    rw [eq j]
    exact (good j (fun k _ => v k)).2 i h

theorem tends_right : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds

theorem linear_fee (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), b*x ≤ ε := by
  have t := tends_right.const_mul b
  rw [mul_zero] at t
  exact t.eventually (ge_mem_nhds he)

theorem square_fee (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), (b*x)^2 ≤ ε := by
  have t := (tends_right.const_mul b).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at t
  exact t.eventually (ge_mem_nhds he)

theorem Young.fee {Φ : ℝ → ℝ} (h : Young Φ) {b : ℝ} (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), x^2 * Φ (b/x) ≤ ε := by
  have v : Tendsto (fun x : ℝ => b/x) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hb
  have t := (h.small.comp v).const_mul (b^2)
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds he),self_mem_nhdsWithin] with x hx xp
  have p : 0 < x := xp
  refine Eq.trans_le ?_ hx
  change _ = b^2 * (Φ (b/x) / (b/x)^2)
  field_simp

end CutOverlaps.History.Tail
end

/-! A finite string on distinct sites has the uniform rank law. Replacing it by an independent uniform string preserves the entire tape. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
namespace Ribbon
attribute [local instance] Digit.flat_prob
variable {b r : ℕ}

def code (b r : ℕ) : (Fin r → Fin b) ≃ Fin (b^r) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])

def read (s : Fin r → ℤ) (x : Path (Fin b)) : Fin (b^r) := code b r (x ∘ s)

def write (s : Fin r → ℤ) (x : Path (Fin b)) (a : Fin (b^r)) : Path (Fin b) :=
  fun k => if h : k ∈ range s then (code b r).symm a h.choose else x k

variable (s : Fin r → ℤ)

theorem read_m : Measurable (read (b := b) s) :=
  (measurable_of_countable (code b r)).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (s i))

theorem write_m : Measurable (fun z : Path (Fin b) × Fin (b^r) => write s z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro k
  by_cases h : k ∈ range s
  · simp only [write,dif_pos h]
    exact (measurable_of_countable (fun a => (code b r).symm a h.choose)).comp measurable_snd
  simp only [write,dif_neg h]
  exact (measurable_pi_apply _).comp measurable_fst

theorem write_in (hs : Function.Injective s) (x : Path (Fin b)) (a : Fin (b^r)) (i : Fin r) :
    write s x a (s i) = (code b r).symm a i := by
  have h : s i ∈ range s := ⟨i,rfl⟩
  rw [write,dif_pos h,hs h.choose_spec]

theorem write_out (x : Path (Fin b)) (a : Fin (b^r)) {k : ℤ} (hk : k ∉ range s) :
    write s x a k = x k := by rw [write,dif_neg hk]

theorem read_write (hs : Function.Injective s) (x : Path (Fin b)) (a : Fin (b^r)) :
    read s (write s x a) = a := by
  rw [read,show write s x a ∘ s = (code b r).symm a from funext (write_in s hs x a),
    Equiv.apply_symm_apply]

variable [NeZero b]

abbrev iid (b : ℕ) [NeZero b] := Line.independent (Digit.flat b)

theorem flat (hs : Function.Injective s) :
    MeasurePreserving (read s) (iid b) (Digit.flat (b^r)) := by
  refine ⟨read_m _,Measure.ext_of_singleton fun a => ?_⟩
  let I := Finset.univ.image s
  let d := write s (fun _ => 0) a
  have pre : (read (b := b) s) ⁻¹' {a} = (I : Set ℤ).pi (fun k => {d k}) := by
    ext x
    change code b r (x ∘ s) = a ↔ ∀ k ∈ I, x k = d k
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    constructor
    · intro h k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact (congrFun h i).trans (write_in s hs _ _ i).symm
    intro h
    funext i
    exact (h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans (write_in s hs _ _ i)
  rw [Measure.map_apply (read_m _) (measurableSet_singleton a),pre,iid,Line.independent,
    Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp only [Digit.single,Finset.prod_const,I,Finset.card_image_of_injective _ hs,
    Finset.card_univ,Fintype.card_fin,Nat.cast_pow,one_div,ENNReal.inv_pow]

theorem refresh (hs : Function.Injective s) :
    MeasurePreserving (fun z : Path (Fin b) × Fin (b^r) => write s z.1 z.2)
      ((iid b).prod (Digit.flat (b^r))) (iid b) := by
  let h := (MeasurePreserving.id (iid b)).prod (flat (b := b) s hs)
  have e : (fun z : Path (Fin b) × Fin (b^r) => write s z.1 z.2) ∘
      Prod.map id (read s) = Refresh.merge (range s) := by
    funext z k
    by_cases hk : k ∈ range s
    · obtain ⟨i,rfl⟩ := hk
      simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,Refresh.merge,
        if_pos (mem_range_self i),write_in s hs,read,Equiv.symm_apply_apply]
    simp only [Function.comp_apply,Prod.map_fst,id_eq,Refresh.merge,if_neg hk,write_out _ _ _ hk]
  refine ⟨write_m _,?_⟩
  rw [←h.map_eq,Measure.map_map (write_m s) h.measurable,e]
  exact (Refresh.merged (Digit.flat b) _).map_eq

end Ribbon

end CutOverlaps.History.Tail
end

/-! State-dependent lengths, departure errors and cyclic alphabet sizes are specified before any positive probabilities are chosen. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Schedule (n : ℕ) where
  N : ℕ → ℕ
  wide : ∀ j, n+1 ≤ N j
  grow : Tendsto N atTop atTop
  radius : ℕ → ℕ
  δ : ℕ → ℝ
  possible : ∀ j, 0 < δ j

variable {n : ℕ} {Φ : ℝ → ℝ} {ε : ℝ} {α : ℕ → ℝ}

namespace Schedule
variable (s : Schedule n)

theorem size (j : ℕ) : 0 < s.N j := (Nat.zero_lt_succ n).trans_le (s.wide j)

theorem width (j : ℕ) : 1 ≤ (s.N j : ℝ) := by exact_mod_cast s.size j

def cap (j : ℕ) := √(s.N j:ℝ)

theorem cap_ge (j : ℕ) : 1 ≤ s.cap j := Real.one_le_sqrt.mpr (s.width j)

theorem cap_pos (j : ℕ) : 0 < s.cap j := zero_lt_one.trans_le (s.cap_ge j)

def fee (j : ℕ) := 2 * (s.radius j : ℝ) * (1 + Real.log (s.N j))

theorem fee_nn (j : ℕ) : 0 ≤ s.fee j := by
  have h := Real.log_nonneg (s.width j)
  unfold fee
  positivity

def own (Φ : ℝ → ℝ) (ε : ℝ) (j : ℕ) (x : ℝ) :=
  x ≤ 1/4 ∧ x ≤ ε * share j ∧ Real.negMulLog x ≤ allowance n j ∧
  s.radius j * x ≤ allowance n j ∧
  x^2 * (s.cap j / x) ^ powerIndex n ≤ allowance n j ∧
  x^2 * Φ (zoom n * (s.cap j / x)) ≤ allowance n j

def earlier (i j : ℕ) (a x : ℝ) :=
  x ≤ (s.δ i * a / 3) * share (j-(i+1)) ∧
  (s.cap i / a * x)^2 ≤ allowance n i * share (j-(i+1)) ∧
  s.fee j * x ≤ a * (allowance n i * share (j-(i+1)))

theorem can_own (h : Young Φ) (he : 0 < ε) (j : ℕ) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), s.own Φ ε j x := by
  have p := allowance_pos n j
  have e := Real.continuous_negMulLog.continuousAt.tendsto.comp tends_right
  rw [Real.negMulLog_zero] at e
  have v := (Young.power (power_ge n) (power_lt n)).fee (s.cap_pos j) p
  have z : 0 < zoom n := by unfold zoom; positivity
  have u := h.fee (mul_pos z (s.cap_pos j)) p
  filter_upwards [tends_right.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    tends_right.eventually (ge_mem_nhds (mul_pos he (share_pos j))),
    e.eventually (ge_mem_nhds p),linear_fee (s.radius j) p,v,u] with x small tiny ent r v' u'
  exact ⟨small,tiny,ent,r,v',by rwa [←mul_div_assoc]⟩

theorem can_follow (i j : ℕ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), s.earlier i j a x := by
  have p := mul_pos (allowance_pos n i) (share_pos (j-(i+1)))
  have d := mul_pos (div_pos (mul_pos (s.possible i) ha) (by norm_num : (0:ℝ)<3))
    (share_pos (j-(i+1)))
  exact (tends_right.eventually (ge_mem_nhds d)).and
    ((square_fee (s.cap i / a) p).and (linear_fee (s.fee j) (mul_pos ha p)))

end Schedule

end CutOverlaps.History.Tail
end

/-! Each time has a fresh independent vector of biased cyclic ranks. At a chosen centre the needed component realizes the conditional distribution of the right leg. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts
namespace Digit
attribute [local instance] flat_prob
variable {N : ℕ} [NeZero N]

def draw (N : ℕ) := (flat N).withDensity (fun i => ENNReal.ofReal (rank i))

instance draw_prob : IsProbabilityMeasure (draw N) where
  measure_univ := by rw [draw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,flat_rank]

theorem fresh (a : Fin N) (f : Fin N → ℝ≥0∞) :
    ∫⁻ i, f (a-i) ∂draw N = ∫⁻ j, entry N (a,j) * f j ∂flat N := by
  have h : MeasurePreserving (fun i => a-i) (flat N) (flat N) :=
    ⟨measurable_of_countable _,relabel (Equiv.subLeft a)⟩
  rw [draw,lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _),←h.lintegral_comp (measurable_of_countable
      (fun j => entry N (a,j) * f j))]
  simp only [entry,sub_sub_cancel,Pi.mul_apply]

end Digit

open MobiusOverlaps.Cuts
attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {b : ℕ} [NeZero b]

abbrev Tracks (b : ℕ) := Path (Fin b) × Path (Fin b)
abbrev Packet (r : ℕ → ℕ) (b : ℕ) := (j : ℕ) → Fin (b^(r j))
abbrev Noise (r : ℕ → ℕ) (b : ℕ) := Tracks b × Path (Packet r b)

abbrev seed (r : ℕ → ℕ) (b : ℕ) [NeZero b] : Measure (Packet r b) :=
  Measure.infinitePi (fun j => Digit.draw (b^(r j)))

abbrev raw (b : ℕ) [NeZero b] := (Ribbon.iid b).prod (Ribbon.iid b)
abbrev law (r : ℕ → ℕ) (b : ℕ) [NeZero b] : Measure (Noise r b) :=
  (raw b).prod (Line.independent (seed r b))

theorem slot (j : ℕ) :
    MeasurePreserving (fun x : Packet r b => x j) (seed r b) (Digit.draw (b^(r j))) :=
  ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩

theorem draw (j : ℕ) (a : Fin (b^(r j))) (f : Fin (b^(r j)) → ℝ≥0∞) :
    ∫⁻ x, f (a - x j) ∂seed r b = ∫⁻ v, Digit.entry _ (a,v) * f v ∂Digit.flat (b^(r j)) :=
  ((slot j).lintegral_comp (measurable_of_countable (fun i => f (a-i)))).trans (Digit.fresh a f)

def reroll (i : ℤ) (z : Noise r b) (d : Packet r b) : Noise r b :=
  (z.1,Function.update z.2 i d)

theorem packet (i : ℤ) :
    MeasurePreserving (fun u : Noise r b × Packet r b => reroll i u.1 u.2)
      ((law r b).prod (seed r b)) (law r b) :=
  Refresh.right (Refresh.update (seed r b) i) (raw b)

end Ink

end CutOverlaps.History.Tail
end

/-! The simultaneous mass choice, including the child flow, the double second-moment sum, the entropy, and both diagonal integrability tests. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Spaced {n : ℕ} (s : Schedule n) (Φ : ℝ → ℝ) (ε : ℝ) (α : ℕ → ℝ) : Prop where
  target : 0 < ε
  pos : ∀ j, 0 < α j
  small : ∀ j, s.own Φ ε j (α j)
  follow : ∀ i j, i < j → s.earlier i j (α i) (α j)

variable {n : ℕ} {Φ : ℝ → ℝ} {ε : ℝ} {α : ℕ → ℝ}

theorem Schedule.select (s : Schedule n) (h : Young Φ) (he : 0 < ε) :
    ∃ α, Spaced s Φ ε α := by
  obtain ⟨a,p,q,v⟩ := thin _ _ (s.can_own h he) (fun i j _ => s.can_follow i j)
  exact ⟨a,he,p,q,v⟩

theorem by_share {b : ℝ} {f : ℕ → ℝ} (hn : ∀ j, 0 ≤ f j)
    (h : ∀ j, f j ≤ b * share j) : Summable f ∧ ∑' j, f j ≤ b := by
  have a := share_sum.summable.mul_left b
  have r := Summable.of_nonneg_of_le hn h a
  exact ⟨r,(r.tsum_le_tsum h a).trans_eq (by rw [tsum_mul_left,share_sum.tsum_eq,mul_one])⟩
variable {s : Schedule n}
namespace Spaced
variable (u : Spaced s Φ ε α)
include u

theorem mass : Summable α ∧ ∑' j, α j ≤ ε :=
  by_share (fun j => (u.pos j).le) (fun j => (u.small j).2.1)

theorem quarter (j : ℕ) : α j ≤ 1/4 := (u.small j).1

theorem entropy : Summable (fun j => Real.negMulLog (α j)) ∧
    ∑' j, Real.negMulLog (α j) ≤ scale n :=
  by_share (fun j => Real.negMulLog_nonneg (u.pos j).le
    ((u.quarter j).trans (by norm_num))) (fun j => (u.small j).2.2.1)

theorem duration : Summable (fun j => (s.radius j:ℝ) * α j) ∧
    ∑' j, (s.radius j:ℝ) * α j ≤ scale n :=
  by_share (fun j => mul_nonneg (Nat.cast_nonneg _) (u.pos j).le)
    (fun j => (u.small j).2.2.2.1)

theorem powers : ∑' j, squareCost (α j) * ENNReal.ofReal ((s.cap j / α j) ^ powerIndex n) ≤
    ENNReal.ofReal (scale n) := by
  apply spend
  intro j
  rw [squareCost,←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (u.small j).2.2.2.2.1

theorem young : ∑' j, squareCost (α j) * ENNReal.ofReal (Φ (zoom n * (s.cap j / α j))) ≤
    ENNReal.ofReal (scale n) := by
  apply spend
  intro j
  rw [squareCost,←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (u.small j).2.2.2.2.2

theorem children (i : ℕ) : ∑' k, α (i+1+k) ≤ s.δ i * α i / 3 := by
  refine (by_share (f := fun k => α (i+1+k)) (b := s.δ i * α i / 3)
    (fun k => (u.pos _).le) (fun k => ?_)).2
  simpa only [Nat.add_sub_cancel_left] using (u.follow i (i+1+k) (by omega)).1

theorem sparse (i : ℕ) : ∑' k, squareCost (s.cap i / α i * α (i+1+k)) ≤
    ENNReal.ofReal (allowance n i) := by
  apply spend_share (allowance_pos n i).le
  intro k
  apply ENNReal.ofReal_le_ofReal
  simpa only [Nat.add_sub_cancel_left] using (u.follow i (i+1+k) (by omega)).2.1

theorem other (i : ℕ) :
    ∑' k, ENNReal.ofReal (s.fee (i+1+k) * α (i+1+k) / α i) ≤
      ENNReal.ofReal (allowance n i) := by
  apply spend_share (allowance_pos n i).le
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (u.pos i),mul_comm _ (α i)]
  simpa only [Nat.add_sub_cancel_left] using (u.follow i (i+1+k) (by omega)).2.2

theorem double :
    ∑' i, ∑' k, ENNReal.ofReal (s.fee (i+1+k) * α (i+1+k) / α i) ≤
      ENNReal.ofReal (scale n) := spend u.other

end Spaced

end CutOverlaps.History.Tail
end

/-! Assign all unused mass to the root. The real entropy series is absolutely summable, the root is the unique largest atom, and its mass can be prescribed arbitrarily close to one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def probabilities (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 - ∑' j, α j
  | j+1 => α j

theorem probabilities_zero (α : ℕ → ℝ) : probabilities α 0 = 1 - ∑' j, α j := rfl
theorem probabilities_next (α : ℕ → ℝ) (j : ℕ) : probabilities α (j+1) = α j := rfl

variable {n : ℕ} {Φ : ℝ → ℝ} {ε : ℝ} {α : ℕ → ℝ}

variable {s : Schedule n}
namespace Spaced
variable (u : Spaced s Φ ε α)
include u

theorem root_lower : 1 - ε ≤ probabilities α 0 :=
  sub_le_sub_left u.mass.2 _

theorem root_upper : probabilities α 0 ≤ 1 :=
  sub_le_self _ (tsum_nonneg (fun j => (u.pos j).le))

theorem root_large (he : ε ≤ 1/4) : 3/4 ≤ probabilities α 0 := by
  linarith only [he,u.root_lower]

theorem unique_root (he : ε ≤ 1/4) (j : ℕ) : probabilities α (j+1) < probabilities α 0 :=
  (u.quarter j).trans_lt ((by norm_num : (1:ℝ)/4 < 3/4).trans_le (u.root_large he))

theorem all_positive (he : ε ≤ 1/4) (j : ℕ) : 0 < probabilities α j := by
  cases j with
  | zero => exact (by norm_num : (0:ℝ) < 3/4).trans_le (u.root_large he)
  | succ i => exact u.pos i

theorem series : Summable (probabilities α) := by
  rw [←summable_nat_add_iff 1]
  exact u.mass.1

theorem normalized : ∑' j, probabilities α j = 1 := by
  rw [u.series.tsum_eq_zero_add]
  simp only [probabilities_next,probabilities_zero,sub_add_cancel]

theorem normalized_enn (he : ε ≤ 1/4) :
    ∑' j, ENNReal.ofReal (probabilities α j) = 1 := by
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => (u.all_positive he j).le) u.series,
    u.normalized,ENNReal.ofReal_one]

theorem entropy_summable : Summable (fun j => Real.negMulLog (probabilities α j)) := by
  rw [←summable_nat_add_iff 1]
  exact u.entropy.1

theorem entropy_bound : ∑' j, Real.negMulLog (probabilities α j) ≤
    Real.negMulLog (probabilities α 0) + scale n := by
  rw [u.entropy_summable.tsum_eq_zero_add]
  exact add_le_add_right u.entropy.2 _

theorem gap (lim : ε ≤ scale n) : squareCost (1 - probabilities α 0) ≤ ENNReal.ofReal (scale n) := by
  have h : 0 ≤ 1 - probabilities α 0 := sub_nonneg.mpr u.root_upper
  have h' : 1 - probabilities α 0 ≤ scale n := by linarith only [u.root_lower,lim]
  have le : scale n ≤ 1 := (div_le_one (by positivity : (0:ℝ) < n+1)).mpr (by simp)
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [h,h',le,mul_nonneg h (sub_nonneg.mpr (h'.trans le))])

theorem mismatch (he : ε ≤ 1/4) (lim : ε ≤ scale n) :
    1 - ENNReal.ofReal (probabilities α 0)^2 ≤ 2 * ENNReal.ofReal (scale n) := by
  have p := u.all_positive he 0
  have h : 1 - (probabilities α 0)^2 ≤ 2 * scale n := by
    nlinarith only [lim,u.root_lower,sq_nonneg (probabilities α 0 - 1)]
  have e := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sub _ (sq_nonneg _),ENNReal.ofReal_one,
    ENNReal.ofReal_pow p.le,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] at e
  exact e

end Spaced

end CutOverlaps.History.Tail
end
