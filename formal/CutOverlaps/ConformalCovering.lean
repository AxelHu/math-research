import CutOverlaps.ConformalSubsystems
import CutOverlaps.MeasureDimension
import DistinctPressure.PressureBox
import DistinctPressure.PressureBoxLimit
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Explicit finite nets in a bounded coordinate cube. The centers
of the resulting cover are actual points of the original compact set. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Metric Module DistinctPressure.Pressure.Covers
variable {D : ℝ≥0} {φ : K → Fin n → ℝ} {R : ℝ}

omit [InnerProductSpace ℝ E] in
theorem of_codes (live : K.Nonempty) {J : Type*} [Fintype J] {r : ℝ≥0}
    (tag : K → J) (h : ∀ x y, tag x = tag y → dist x y ≤ (r : ℝ)) :
    coveringNumber r K ≤ ↑(Fintype.card J) := by
  letI : Nonempty K := live.to_subtype
  let c (j : J) := (Function.invFun tag j).val
  let S := Finset.univ.image c
  have sub : (S : Set E) ⊆ K := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact (Function.invFun tag j).property
  have cover : IsCover r K (S : Set E) := by
    apply IsCover.of_subset_iUnion_closedBall
    intro x hx
    let a : K := ⟨x,hx⟩
    exact mem_iUnion₂.mpr ⟨c (tag a),Finset.mem_image_of_mem _ (Finset.mem_univ _),
      mem_closedBall.mpr (h a _ (Function.invFun_eq ⟨a,rfl⟩).symm)⟩
  have card := cover.coveringNumber_le_encard sub
  rw [Set.encard_coe_eq_coe_finsetCard] at card
  exact card.trans (ENat.coe_le_coe.mpr (Finset.card_image_le.trans_eq Finset.card_univ))

theorem round_near {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (pos : 0 < δ)
    (e : ⌊x/δ⌋₊ = ⌊y/δ⌋₊) : |x-y| ≤ δ := by
  have low := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg hx pos.le))
  have high := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg hy pos.le))
  have a := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (x/δ))
  have b := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (y/δ))
  rw [e] at a low
  rw [abs_le]
  constructor <;> linarith

omit [InnerProductSpace ℝ E] in
theorem cubeCover (live : K.Nonempty) (anti : AntilipschitzWith D φ)
    (bound : ∀ x, ‖φ x‖ ≤ R) {r : ℝ≥0} (δ : ℝ) (pos : 0 < δ)
    (small : (D:ℝ)*δ ≤ r) :
    coveringNumber r K ≤ ↑((⌊2*R/δ⌋₊ + 1)^n) := by
  have box (x : K) (i : Fin n) : |φ x i| ≤ R := by
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (bound x)
  let tag (x : K) (i : Fin n) : Fin (⌊2*R/δ⌋₊ + 1) :=
    ⟨⌊(φ x i + R)/δ⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (box x i)).2]) pos.le))⟩
  have near (x y : K) (e : tag x = tag y) : dist x y ≤ (r:ℝ) := by
    refine (anti.le_mul_dist x y).trans ((mul_le_mul_of_nonneg_left ?_ D.coe_nonneg).trans small)
    apply (dist_pi_le_iff pos.le).mpr
    intro i
    have nx := (abs_le.mp (box x i)).1
    have ny := (abs_le.mp (box y i)).1
    have z := round_near (x := φ x i + R) (y := φ y i + R)
      (by linarith) (by linarith) pos (congrArg Fin.val (congrFun e i))
    rwa [Real.dist_eq,←add_sub_add_right_eq_sub (φ x i) (φ y i) R]
  simpa only [Fintype.card_fun,Fintype.card_fin] using of_codes live tag near

end CutOverlaps.Lorentz.Distinct
end

/-! The covering exponent in physical space is capped by the
dimension of the smallest generalized sphere. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Metric Module DistinctPressure.Pressure.Covers
variable {D : ℝ≥0} {φ : K → Fin n → ℝ} {R : ℝ}

omit [InnerProductSpace ℝ E] in
theorem cubeUniform (live : K.Nonempty) (compact : IsCompact K)
    (cont : Continuous φ) (anti : AntilipschitzWith D φ) : Uniform K n := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨R,hr⟩ := isCompact_univ.bddAbove_image cont.norm.continuousOn
  have bound (x) : ‖φ x‖ ≤ R := hr (mem_image_of_mem _ (mem_univ x))
  have pos : 0 ≤ R := (norm_nonneg _).trans (bound live.to_subtype.some)
  let d : ℝ := D+1
  have pd : 0 < d := by unfold d; positivity
  refine ⟨(2*R*d+1)^n,fun r pr small => ?_⟩
  let δ := (r:ℝ)/d
  have pδ : 0 < δ := div_pos pr pd
  have he : d * δ = (r:ℝ) := mul_div_cancel₀ _ pd.ne'
  have sub : (D:ℝ)*δ ≤ (r:ℝ) :=
    (mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ d by unfold d; linarith) pδ.le).trans_eq he
  refine ⟨_,cubeCover live anti bound δ pδ sub,?_⟩
  rw [Nat.cast_pow,Real.rpow_natCast,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have low := (le_div_iff₀ pδ).mp (Nat.floor_le (show 0 ≤ 2*R/δ by positivity))
  have t := mul_le_mul_of_nonneg_right low pd.le
  rw [mul_assoc,mul_comm δ,he] at t
  exact add_le_add t small.le

end CutOverlaps.Lorentz.Distinct

namespace CutOverlaps.Lorentz
open Metric Module DistinctPressure.Pressure.Covers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K Ω : Set E} {o : E}
variable {A : Type*} [Finite A] [Nonempty A] {f : A → Lift E}

theorem Core.cover_dimension (q : Core Ω f) (ho : o ∈ Ω)
    (eq : K = range (point f o))
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    Uniform K (dimension K : ℝ) := by
  obtain ⟨c,h,C,D,rank,lip,anti⟩ := q.embedding ho eq moves
  let e := (Module.finBasis ℝ c.W).equivFun.toContinuousLinearEquiv
  have compact : IsCompact K := by rw [eq]; exact q.compact_range ho
  rw [←rank]
  exact Distinct.cubeUniform (q.rich ho eq moves).1 compact
    (e.continuous.comp lip.continuous) (e.antilipschitz.comp anti)

theorem Core.box_bound (q : Core Ω f) (ho : o ∈ Ω)
    (eq : K = range (point f o))
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p) :
    upperBox K ≤ ↑(dimension K) := by
  simpa only [ENNReal.ofReal_natCast] using upper_le K (Nat.cast_nonneg _)
    (q.cover_dimension ho eq moves)

end CutOverlaps.Lorentz
end

/-! Contract on sufficiently long blocks, retaining the original
pressure on the unblocked scales. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit
namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

open DistinctPressure.Pressure
variable [Nontrivial E] [Fintype A] [Nonempty A]

structure Contract (r : Source Ω f K) (m : ℕ) where
  S : System r.products
  positive : 0 < m
  letters : S.letters = r.stage m
  size : S.scale = r.scale

theorem contracts : ∀ᶠ m : ℕ in atTop, Nonempty (Contract r m) := by
  obtain ⟨b,pb,low⟩ := r.prepend
  have lim : Tendsto (fun m : ℕ => r.q.c.constant * r.q.c.ratio^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      r.q.c.ratio_pos.le r.q.c.ratio_lt).const_mul r.q.c.constant
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with m hi hm
  let S : System r.products :=
    { letters := r.stage m
      nonempty := r.stage_nonempty m
      scale := r.scale
      lo := b^m
      hi := r.q.c.constant * r.q.c.ratio^m
      lo_pos := pow_pos pb _
      hi_lt := hi
      unit_scale := r.scale_one
      generator_upper := fun _ h => r.scale_upper h
      prepend_lower := low m
      submult := r.scale_mul }
  exact ⟨⟨S,hm,rfl,rfl⟩⟩

namespace Contract
variable {r : Source Ω f K} (h : Contract r m)

omit [Nontrivial E] [Nonempty A] in
theorem maps (n : ℕ) : h.S.maps n = r.stage (m*n) := by
  rw [System.maps,h.letters,stage,stage,pow_mul]
  have same : (fun x y : r.products => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq r.products) := Subsingleton.elim _ _
  rw [same]

omit [Nontrivial E] [Nonempty A] in
theorem sum (s : ℝ) (n : ℕ) : h.S.Z s n = r.Z s (m*n) := by
  rw [System.Z,h.maps,h.size,Z]

theorem pressure_eq (hs : 0 ≤ s) : h.S.pressure s = m * r.pressure s := by
  have tend : Tendsto (fun n => m*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n h.positive) tendsto_id
  refine tendsto_nhds_unique (h.S.tendsto_pressure hs)
    ((((r.limit hs).comp tend).const_mul (m:ℝ)).congr' ?_)
  filter_upwards with n
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.positive.ne'
  rw [Function.comp_apply,h.sum,Nat.cast_mul,←mul_div_assoc,mul_div_mul_left _ _ hm]

theorem zero_iff (hs : 0 ≤ s) : h.S.pressure s = 0 ↔ r.pressure s = 0 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.positive
  rw [h.pressure_eq hs,mul_eq_zero,or_iff_right hm.ne']

end Contract

theorem root : ∃! s : ℝ, 0 ≤ s ∧ r.pressure s = 0 := by
  obtain ⟨_,⟨h⟩⟩ := r.contracts.exists
  obtain ⟨s,⟨nn,hz⟩,uniq⟩ := h.S.pressure_root
  refine ⟨s,⟨nn,(h.zero_iff nn).mp hz⟩,?_⟩
  rintro t ⟨nt,zero⟩
  exact uniq t ⟨nt,(h.zero_iff nt).mpr zero⟩

theorem strict : StrictAntiOn r.pressure (Set.Ici 0) := by
  obtain ⟨m,⟨h⟩⟩ := r.contracts.exists
  intro s hs t ht lt
  have comp := h.S.pressure_strict hs ht lt
  rw [h.pressure_eq hs,h.pressure_eq ht] at comp
  exact lt_of_mul_lt_mul_left comp (Nat.cast_nonneg m)

end Source
end CutOverlaps.Lorentz.Distinct
end

/-! Isolate the one use of the pointwise dimension theorem.
Only the positive Bernoulli case on finite alphabets is needed.
All other inputs below are theorems about the actual codings. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open Components TestGeometry

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {o : E}

/-- Bernoulli instance of the intrinsic stationary dimension formula.
There is no freeness or regularity hypothesis on the coding map. -/
def BernoulliFormula (Ω : Set E) (o : E) (A : Type*) : Prop :=
  ∀ [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (f : A → Lift E) (_q : Core Ω f) (_ho : o ∈ Ω)
    (h : ∀ i, (f i).forward (range (Core.point f o))),
    (¬ ∃ p : Option E, ∀ i, (f i).act p = p) →
    ∀ (ν : Measure A) [IsProbabilityMeasure ν], (∀ i, 0 < ν.real {i}) →
      let p := Line.bernoulli ν
      Ball.Hausdorff (p.law.map (Core.point f o))
        (min (dimension (range (Core.point f o)) : ℝ)
          (rateOf (intrinsic f h) p / Core.exponent f o p))

theorem small_cost {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (small : p ≤ q^s) :
    s * CutOverlaps.bits q ≤ CutOverlaps.bits p := by
  have lower := DistinctPressure.Pressure.bits_le hp small
  rw [DistinctPressure.Pressure.bits_rpow hq] at lower
  simp only [CutOverlaps.bits,neg_div,mul_neg,neg_le_neg_iff]
  exact lower

variable [Nontrivial E] [Fintype A] [Nonempty A]
variable (q : Core Ω f) (ho : o ∈ Ω)
variable (h : ∀ i, (f i).forward (range (Core.point f o)))
variable (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p)
variable (free : Free f (range (Core.point f o)))
variable (measure : BernoulliFormula Ω o A)

include q ho h moves free measure

theorem free_lower [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (pos : ∀ i, 0 < ν.real {i})
    (cap : s ≤ dimension (range (Core.point f o)))
    (small : ∀ i, ∀ x ∈ range (Core.point f o), ν.real {i} ≤ (f i).scale (some x) ^ s) :
    ENNReal.ofReal s ≤ dimH (range (Core.point f o)) := by
  let p := Line.bernoulli ν
  have dim := measure f q ho h moves ν pos
  have bound : s * Core.exponent f o p ≤ rateOf (intrinsic f h) p := by
    rw [free.rate h ν pos,Core.exponent,←integral_const_mul]
    apply integral_mono ((q.speed_integrable ho p).const_mul s) (History.Sets.paid ν)
    intro w
    exact small_cost (pos (w 0)) (Lift.scale_pos _ _) (small _ _ (mem_range_self _))
  have full : p.law.map (Core.point f o) (range (Core.point f o)) ≠ 0 := by
    rw [Measure.map_apply (q.point_measurable ho) (q.compact_range ho).isClosed.measurableSet,
      preimage_range,measure_univ]
    exact one_ne_zero
  exact (ENNReal.ofReal_le_ofReal (le_min cap
    ((le_div_iff₀ (q.positive ho p)).mpr bound))).trans (dim.positive _ full)

theorem weights_lower (w : A → ℝ) (pos : ∀ i, 0 < w i) (total : ∑ i, w i = 1)
    (cap : s ≤ dimension (range (Core.point f o)))
    (small : ∀ i, ∀ x ∈ range (Core.point f o), w i ≤ (f i).scale (some x) ^ s) :
    ENNReal.ofReal s ≤ dimH (range (Core.point f o)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  haveI := Line.Iid.probability_law w pos total
  have atom := Line.Iid.letter w pos
  exact free_lower q ho h moves free measure (Line.Iid.law w)
    (fun i => (pos i).trans_eq (atom i).symm) cap
    (fun i x hx => (atom i).trans_le (small i x hx))

end CutOverlaps.Lorentz.Distinct
end

/-! A stopped cover in the ambient metric. The monoid acts directly
on the subtype K. Its scale controls the image diameter by the
two-point identity, including for disconnected compact sets. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open Transmit
namespace Source
variable [FiniteDimensional ℝ E] (r : Source Ω f K)

open DistinctPressure.Pressure DistinctPressure.Pressure.Covers Metric

theorem preimage (n : ℕ) (z : K) : ∃ w : List A, w.length = n ∧ ∃ x : K, r.onK w x = z := by
  induction n generalizing z with
  | zero => exact ⟨[],rfl,z,Subtype.ext rfl⟩
  | succ n ih =>
    obtain ⟨i,y,hy,e⟩ := r.back z z.property
    obtain ⟨w,len,x,hx⟩ := ih ⟨y,hy⟩
    refine ⟨i::w,by simp [len],x,?_⟩
    rw [show i::w = [i]++w from rfl,r.onK_mul]
    change r.onK [i] (r.onK w x) = z
    rw [hx]
    apply Subtype.ext
    change evaluate (f i * 1).act y = _
    rw [mul_one,e]

def radius := max 1 r.q.c.M

omit [FiniteDimensional ℝ E] in
theorem wide : 1 ≤ r.radius := le_max_left _ _

variable [Fintype A]

theorem preimages (a : Contract r m) : a.S.Preimages (univ : Set K) := by
  intro z _
  obtain ⟨w,len,x,hx⟩ := r.preimage m z
  rw [a.letters]
  exact ⟨r.value w,r.mem_stage.mpr ⟨_,len,rfl⟩,x,mem_univ _,hx⟩

variable [Nontrivial E]

theorem diameter (a : r.products) (x y : K) :
    dist (a.val x).val (a.val y).val ≤ r.scale a * r.radius := by
  let w := r.spell a
  have h := product_forward f r.forward w
  have e : r.onK w = a.val := congrArg Subtype.val (r.spelled a)
  rw [←e]
  let F := product f w
  have eq := F.distance (F.eval_eq h x.property) (F.eval_eq h y.property)
  have low : 0 ≤ r.scale a := (r.scale_pos a).le
  have bound (z : K) : F.scale (some z.val) ≤ r.scale a :=
    F.le_size h r.compact z.property
  have near : dist x.val y.val ≤ r.radius :=
    (r.q.c.length _ (r.inside x.property) _ (r.inside y.property)).trans (le_max_right _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left near low)
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg low dist_nonneg)).mp
  rw [mul_pow,pow_two (r.scale a)]
  exact eq.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul (bound x) (bound y) (F.scale_pos _).le low) (sq_nonneg _))

namespace Contract
variable {r : Source Ω f K} (a : Contract r m)

theorem centers {N : ℕ} {ρ : ℝ≥0} (hr : (ρ:ℝ) < 1)
    (hN : a.S.hi^N ≤ (ρ:ℝ)/r.radius) :
    coveringNumber ρ K ≤ ↑(a.S.stopped ((ρ:ℝ)/r.radius) N).card := by
  obtain ⟨x,hx⟩ := r.rich.1
  have pos : 0 < r.radius := one_pos.trans_le r.wide
  have small : (ρ:ℝ)/r.radius < 1 := (div_lt_one pos).mpr (hr.trans_le r.wide)
  let V := a.S.stopped ((ρ:ℝ)/r.radius) N
  let c (g : r.products) := (g.val ⟨x,hx⟩).val
  let S := V.image c
  have sub : (S : Set E) ⊆ K := by
    intro z hz
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hz
    exact (g.val ⟨x,hx⟩).property
  have cover : IsCover ρ K (S : Set E) := by
    apply IsCover.of_subset_iUnion_closedBall
    intro z hz
    obtain ⟨g,hg,y,_,e⟩ := a.S.stopped_cover (r.preimages a) small hN
      (z := (⟨z,hz⟩ : K)) (mem_univ _)
    have low := (a.S.stopped_member hg).2
    rw [a.size] at low
    refine mem_iUnion₂.mpr ⟨c g,Finset.mem_image_of_mem _ hg,mem_closedBall.mpr ?_⟩
    have eq : (g.val y).val = z := congrArg Subtype.val e
    exact eq ▸ (r.diameter g y ⟨x,hx⟩).trans ((le_div_iff₀ pos).mp low)
  have card := cover.coveringNumber_le_encard sub
  rw [Set.encard_coe_eq_coe_finsetCard] at card
  exact card.trans (ENat.coe_le_coe.mpr Finset.card_image_le)

end Contract
end Source
end CutOverlaps.Lorentz.Distinct
end

/-! Negative pressure supplies an ambient box bound. The
Hausdorff lower bound will therefore suffice simultaneously for
packing, both box dimensions and the actual logarithmic limit. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open DistinctPressure.Pressure DistinctPressure.Pressure.Covers Metric

def Dimensions (K : Set E) (D : ℝ) : Prop :=
  let d := ENNReal.ofReal D
  (dimH K = d ∧ packing K = d ∧ lowerBox K = d ∧ upperBox K = d) ∧
    Tendsto (quotient K) (𝓝[>] 0) (𝓝 D)

namespace Source
variable [FiniteDimensional ℝ E] [Nontrivial E] [Fintype A] [Nonempty A] (r : Source Ω f K)

theorem positive_below (hs : 0 ≤ s) (lt : s < t) (root : r.pressure t = 0) :
    0 < r.pressure s := by
  simpa only [root] using r.strict hs (hs.trans lt.le) lt

theorem uniform (hs : 0 ≤ s) (zero : r.pressure s = 0) (ht : s < t) :
    Uniform K t := by
  obtain ⟨m,⟨a⟩⟩ := r.contracts.exists
  have summable := a.S.Z_summable_above hs ((a.zero_iff hs).mpr zero) ht
  have pos := one_pos.trans_le r.wide
  refine ⟨(a.S.letters.card * ∑' n, a.S.Z t n)*r.radius^t,?_⟩
  intro ρ hr small
  obtain ⟨N,hN⟩ := a.S.depth_exists (div_pos hr pos)
  refine ⟨_,a.centers small hN,?_⟩
  have cost := a.S.stopped_cost (hs.trans ht.le) (div_pos hr pos).le summable N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg pos.le t))
  rw [mul_assoc,←Real.mul_rpow (div_pos hr pos).le pos.le,div_mul_cancel₀ _ pos.ne']

theorem upper (hs : 0 ≤ s) (zero : r.pressure s = 0) :
    upperBox K ≤ ENNReal.ofReal (min (dimension K : ℝ) s) := by
  rw [ENNReal.ofReal_min,ENNReal.ofReal_natCast]
  refine le_min (r.q.box_bound r.ho r.eq r.moves) ?_
  have tend := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
  rw [add_zero] at tend
  refine ge_of_tendsto (ENNReal.tendsto_ofReal tend) ?_
  filter_upwards with n
  have h : s < s + 1 / ((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
  exact upper_le K (hs.trans h.le) (r.uniform hs zero h)

theorem of_lower (hs : 0 ≤ s) (zero : r.pressure s = 0)
    (lower : ∀ t : ℝ, 0 < t → t < dimension K → 0 < r.pressure t → ENNReal.ofReal t ≤ dimH K) :
    Dimensions K (min (dimension K : ℝ) s) := by
  have up := r.upper hs zero
  have nn := le_min (Nat.cast_nonneg (dimension K)) hs
  have low : ENNReal.ofReal (min (dimension K : ℝ) s) ≤ dimH K := by
    by_contra! bad
    obtain ⟨x,hx,hx'⟩ := exists_between bad
    have finite : x ≠ ⊤ := ne_of_lt (hx'.trans ENNReal.ofReal_lt_top)
    have pos := ENNReal.toReal_pos (ne_of_gt ((bot_le.trans_lt hx) : 0 < x)) finite
    have back := ENNReal.ofReal_toReal finite
    have small : x.toReal < min (dimension K : ℝ) s := by
      have positive : 0 < min (dimension K : ℝ) s :=
        ENNReal.ofReal_pos.mp (bot_le.trans_lt (hx.trans hx'))
      exact (ENNReal.ofReal_lt_ofReal_iff positive).mp (back.trans_lt hx')
    obtain ⟨cap,lt⟩ := lt_min_iff.mp small
    exact hx.not_ge (back.symm.trans_le (lower _ pos cap (r.positive_below pos.le lt zero)))
  have l := low.trans (dimH_le_lower K)
  refine ⟨⟨le_antisymm ((dimH_le_lower K).trans ((lower_le_upper K).trans up)) low,
    le_antisymm ((packing_le_upper K).trans up) (low.trans (dimH_le_packing K)),
    le_antisymm ((lower_le_upper K).trans up) l,
    le_antisymm up (l.trans (lower_le_upper K))⟩,?_⟩
  exact quotient_limit r.rich.1 nn l up

end Source
end CutOverlaps.Lorentz.Distinct
end

/-! Sublinear overhead. At positive pressure the Gibbs weights at
every sufficiently large level pay the entire distortion and padding. -/

noncomputable section
open Set Filter Topology
open scoped Classical Pointwise ENNReal NNReal
namespace CutOverlaps.Lorentz.Distinct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : Type*} {K Ω : Set E} {f : A → Lift E} {s t : ℝ} {m n : ℕ}

open PlaceSelect.Flags.Code DistinctPressure.Pressure

theorem negligible {e : ℕ → ℕ} (cost : LogCost e) :
    Tendsto (fun n : ℕ => (e n : ℝ)/n) atTop (𝓝 0) := by
  obtain ⟨C,_,bound⟩ := cost.real
  have high : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => Real.log (n+2)/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,←sub_eq_add_neg,add_sub_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp high
  have lim := small.const_mul C
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
  · intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro n
  dsimp only
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (bound _) (Nat.cast_nonneg _)

theorem fee {e : ℕ → ℕ} (cost : LogCost e) (s : ℝ)
    {D B : ℝ} (pd : 0 < D) (pb : 0 < B) :
    Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits ((D * B^(e n))^s)/n)
      atTop (𝓝 0) := by
  have a := tendsto_const_nhds (f := atTop (α := ℕ)) (x := DistinctPressure.Pressure.bits D)
  have u := a.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have v := (negligible cost).mul_const (DistinctPressure.Pressure.bits B)
  have lim := (u.add v).const_mul s
  rw [zero_mul,zero_add,mul_zero] at lim
  refine lim.congr fun n => ?_
  rw [bits_rpow (mul_pos pd (pow_pos pb _)),bits_mul pd (pow_pos pb _),bits_pow]
  ring

namespace Source
variable [FiniteDimensional ℝ E] [Nontrivial E] [Fintype A] [Nonempty A] (r : Source Ω f K)

theorem pays {e : ℕ → ℕ} (cost : LogCost e) (hs : 0 ≤ s) (pos : 0 < r.pressure s)
    {D B : ℝ} (pd : 0 < D) (pb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, (D*B^(e n))^s ≤ r.Z s n := by
  filter_upwards [(fee cost s pd pb).eventually_lt_const pos,eventually_gt_atTop 0]
    with n low hn
  apply (bits_le_iff (Real.rpow_pos_of_pos (by positivity) s) (r.Z_pos _ _)).mp
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp low).le.trans (r.level_gain hs hn)

end Source
end CutOverlaps.Lorentz.Distinct
end
