import CutOverlaps.JunctionLengths

/-! The law on the countable return alphabet reproduces the actual
conditional distribution of every measurable future code. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

def Causal {E : Type*} (Y : Path A → E) :=
  ∀ x y, future x = future y → Y x = Y y

namespace Trip

variable [Countable A]

theorem expand_m : Measurable (expand (p := p) (s := s)) := by
  apply measurable_pi_lambda
  intro i U _
  have e : (fun u : Path (Trip p s) => expand u i) ⁻¹' U =
      {u | ∃ h : i.toNat < (serial (chunk (i.toNat+1) u)).length,
        (serial (chunk (i.toNat+1) u))[i.toNat]'h ∈ U} := by
    ext u
    exact ⟨fun h => ⟨long u _,h⟩,fun ⟨_,h⟩ => h⟩
  rw [e]
  exact chunk_m _ (fun w => ∃ h : i.toNat < (serial w).length,
    (serial w)[i.toNat]'h ∈ U)

theorem restore (hs : s ∈ p.active) :
    ∀ᵐ x ∂p.atState s, future (expand (blocks hs x)) = future x := by
  filter_upwards [ae_all_iff.mpr (read_clock hs)] with x h
  funext i
  rw [future_at,future_at,letter _ (long _ (i+1))]
  simp only [initial,h]
  simp only [chunk,List.getElem_ofFn]

variable [MeasurableSingletonClass A] {E : Type*} [MeasurableSpace E] {Y : Path A → E}

theorem source (hs : s ∈ p.active) (m : Measurable Y) (h : Causal Y) :
    (induced hs).μ.map (Y ∘ expand) = (p.atState s).map Y := by
  change ((p.atState s).map (blocks hs)).map (Y ∘ expand) = _
  rw [Measure.map_map (m.comp expand_m) (blocks_m hs)]
  exact Measure.map_congr ((restore hs).mono fun _ e => h _ _ e)

end Trip

end CutOverlaps.History.Junction
end

/-! Removing the two endpoint labels has sublinear cost even if their
entropies are infinite. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {B : Set (Path A)} {a : ℕ} {c : ℝ}

theorem charge_le (ν : Measure (Path A)) [IsProbabilityMeasure ν] (n : ℕ) :
    d.charge ν n ≤ d.free ν n :=
  (Report.conditional_cost _ (Report.uniform ν (d.representative n)).1).2

theorem gap (m : MeasurableSet B) (live : p.μ B ≠ 0) :
    let ν := ProbabilityTheory.cond p.μ B
    Tendsto (fun n : ℕ => d.free ν n / n - d.charge ν n / n) atTop (𝓝 0) := by
  let ν := ProbabilityTheory.cond p.μ B
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure live
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (d.charge_le ν n) (Nat.cast_nonneg _)))
  intro b hb
  have l := (((vanishing p).const_mul 2).const_mul (p.μ.real B)⁻¹).mul_const (symbol A)
  rw [mul_zero,mul_zero,zero_mul] at l
  obtain ⟨k,hk⟩ := (l.eventually (gt_mem_nhds hb)).exists
  let c := ((box k).card + 1:ℝ)/Real.log 2
  let q := (p.μ.real B)⁻¹ * (2*p.μ.real (tail p k))
  have upper : 0 + q * symbol A < b := by rwa [zero_add]
  have small := ((tendsto_const_nhds (x := c)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add_const (q * symbol A)
  filter_upwards [small.eventually (gt_mem_nhds upper),eventually_gt_atTop (0:ℕ)] with n h hn
  have le := Report.endpoint_price ν (d.representative n) (ends p n) (box k)
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,mul_div_assoc] at le
  have price : d.free ν n ≤ d.charge ν n + c + q * (n * symbol A) :=
    le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (extra m k n)
      (mul_nonneg (Nat.cast_nonneg _) (symbol_nn A))))
  apply lt_of_le_of_lt _ h
  rw [←sub_div,div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,
    div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  linarith only [price]

end Scheme

end CutOverlaps.History.Junction
end

/-! An exact induced-product report is a countable canonical raw-word
representative. Its equality test is equality on the true affine
quotient, without any chosen coordinates. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

open Trip
variable [Countable A]

def returned (s k : ℕ) : Report (Path (Trip p s)) (List A) where
  read u := d.choose id s s (serial (chunk k u))
  row w := chunk_m _ (fun z => d.choose id s s (serial z) = w)

theorem returned_iff (s k : ℕ) (u v : Path (Trip p s)) :
    d.returned s k u = d.returned s k v ↔
    d.Same s s (serial (chunk k u)) (serial (chunk k v)) :=
  d.choose_eq id s s _ _

variable [MeasurableSingletonClass A]

def observed (hs : s ∈ p.active) (k : ℕ) :=
  (d.returned s k).pull (blocks_m hs)

theorem clock_view (hs : s ∈ p.active) (k : ℕ) :
    ∀ᵐ x ∂p.atState s, d.Same s s (chunk (clock p s k x) x) (d.observed hs k x) := by
  filter_upwards [read_clock hs k] with x h
  rw [←h]
  exact d.choose_same id s s _

theorem convertible (hs : s ∈ p.active) (k n : ℕ) :
    ∀ᵐ x ∂p.atState s,
      (∀ z ∈ p.room d.Y s, points d.f (chunk (clock p s k x) x) z -
        d.adjust (List.ofFn (d.representative n x)) (Trip.extra p s k n x) z ∈ d.V s) ∧
      (∀ z ∈ p.room d.Y (p.state (shift n x)), points d.f (chunk n x) z -
        d.adjust (d.observed hs k x) (reverse (Trip.extra p s k n x)) z ∈ d.V s) := by
  have here : ∀ᵐ x ∂p.atState s, p.state x = s :=
    (p.at_iff s).mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [here,Trip.back hs k,d.clock_view hs k,track p s] with x hx h he r
  have e := d.represents n x
  rw [hx] at e
  have e' : d.Same s (p.state (shift (clock p s k x) x)) (chunk (clock p s k x) x)
      (d.observed hs k x) := by rwa [h]
  have both := d.adjust_both r e e'
  rw [h] at both
  exact both

end Scheme

end CutOverlaps.History.Junction
end

/-! Return letters are actual affine products. Their action on the
support and on subspaces agrees with the ambient word products. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : A → E ≃ᵃ[ℝ] E} {Y : Path A → E}

def product (f : A → E ≃ᵃ[ℝ] E) : List A → E ≃ᵃ[ℝ] E
  | [] => AffineEquiv.refl _ _
  | a :: w => (product f w).trans (f a)

omit [MeasurableSpace A] in
theorem product_apply (f : A → E ≃ᵃ[ℝ] E) (w : List A) (z : E) :
    product f w z = points f w z := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (f a) ih

omit [MeasurableSpace A] in
theorem product_space (f : A → E ≃ᵃ[ℝ] E) (w : List A) (L : AffineSubspace ℝ E) :
    spaces (product f w) L = flats f w L := by
  ext x
  obtain ⟨z,rfl⟩ := (product f w).surjective x
  rw [show spaces (product f w) L = L.map (product f w).toAffineMap from rfl,
    ←AffineEquiv.coe_toAffineMap,AffineSubspace.mem_map_iff_mem_of_injective
      (product f w).injective,AffineEquiv.coe_toAffineMap,product_apply,acts]

omit [MeasurableSpace A] in
theorem product_plane (f : A → E ≃ᵃ[ℝ] E) (w : List A) (T : Submodule ℝ E) :
    direction (product f w) T = planes f w T := by
  induction w with
  | nil =>
    change T.map (LinearMap.id (R := ℝ) (M := E)) = _
    rw [Submodule.map_id]
    rfl
  | cons a w ih =>
    change T.map ((f a).linear.toLinearMap.comp (product f w).linear.toLinearMap) =
      direction (f a) (planes f w T)
    rw [Submodule.map_comp,←ih]
    rfl

def action (f : A → E ≃ᵃ[ℝ] E) (i : Trip p s) := product f i.word

theorem coded (c : Coded f Y) (h : Causal Y) :
    Coded (action (p := p) (s := s) f) (Y ∘ expand) := by
  intro u
  have z := c.iterate (expand u) (u 0).word.length
  rw [beginning,h _ _ (rest u)] at z
  change _ = product f (u 0).word (Y (expand (shift 1 u)))
  rwa [product_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem causal (h : Causal Y) : Causal (Y ∘ (expand (p := p) (s := s))) := by
  intro u v e
  apply h
  funext n
  rw [future_at,future_at,letter u (long u (n+1)),letter v (long v (n+1))]
  have same (k : ℕ) : initial u k = initial v k := by
    have a : chunk k u = chunk k v :=
      congrArg List.ofFn (funext fun i => (future_at u i).symm.trans
        ((congrFun e i).trans (future_at v i)))
    exact congrArg serial a
  simp only [same]
  rfl

end Trip

end CutOverlaps.History.Junction
end

/-! The endpoint-conditional quotient entropy rate exists. Restricting
to any positive event preserves it. This does not require finite entropy
of the common state. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {B : Set (Path A)} {a : ℕ} {c : ℝ}

def prices := Set.range fun a : {a : ℕ // 0 < a} => d.free p.μ a / (a.val : ℝ)

def rate := sInf d.prices

omit [Nonempty A] in
theorem bounded : BddBelow d.prices := by
  refine ⟨0,?_⟩
  rintro _ ⟨a,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => Report.bits_nn p.μ _ _) (Nat.cast_nonneg _)

omit [Nonempty A] in
theorem at_most (h : 0 < a) : d.rate ≤ d.free p.μ a / a :=
  csInf_le d.bounded ⟨⟨a,h⟩,rfl⟩

omit [Nonempty A] in
theorem cheap (h : d.rate < c) : ∃ a : ℕ, 0 < a ∧ d.free p.μ a / a < c := by
  by_contra! bad
  apply h.not_ge
  apply le_csInf (show d.prices.Nonempty from ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩)
  rintro _ ⟨a,rfl⟩
  exact bad _ a.property

theorem upper_free (m : MeasurableSet B) (live : p.μ B ≠ 0) (large : d.rate < c) :
    let ν := ProbabilityTheory.cond p.μ B
    ∀ᶠ n : ℕ in atTop, d.free ν n / n < c := by
  obtain ⟨b,l,r⟩ := exists_between large
  obtain ⟨a,pos,low⟩ := d.cheap l
  filter_upwards [d.upper_charge m live pos low,
    (d.gap m live).eventually (gt_mem_nhds (sub_pos.mpr r))] with n h k
  linarith only [h,k]

def expense (B : Set (Path A)) (n : ℕ) :=
  d.free (ProbabilityTheory.cond p.μ B) n / n + bits (p.μ.real B) / n

theorem upper_expense (m : MeasurableSet B) (large : d.rate < c) :
    ∀ᶠ n : ℕ in atTop, p.μ.real B * d.expense B n ≤ p.μ.real B * c := by
  by_cases live : p.μ B = 0
  · simp [Measure.real_def,live]
  obtain ⟨b,l,r⟩ := exists_between large
  have small := (tendsto_const_nhds (x := bits (p.μ.real B))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [d.upper_free m live l,small.eventually (gt_mem_nhds
    (sub_pos.mpr r))] with n h k
  exact mul_le_mul_of_nonneg_left (show d.expense B n ≤ c from by
    unfold expense
    linarith only [h,k]) measureReal_nonneg

theorem split_price (m : MeasurableSet B) {n : ℕ} (hn : 0 < n) :
    d.rate ≤ p.μ.real B * d.expense B n + p.μ.real Bᶜ * d.expense Bᶜ n := by
  have cost := (Report.uniform p.μ (d.representative n)).1
  have b := add_le_add (Report.adjust_all m cost) (Report.adjust_all m.compl cost)
  rw [integral_add_compl m cost] at b
  apply (d.at_most hn).trans
  simp only [expense,←add_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right b (Nat.cast_nonneg _)

end Scheme

end CutOverlaps.History.Junction
end

/-! The two decoding inequalities do not need a finite endpoint
entropy. In one direction the endpoints are given. In the other
direction both return endpoints are automatically s. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

open Trip
variable [Countable A] [MeasurableSingletonClass A]

theorem to_return (hs : s ∈ p.active) (k n : ℕ) :
    ∀ᵐ x ∂p.atState s, ∀ᵐ y ∂p.atState s,
      ((d.representative n).pair (Trip.extra p s k n)) y =
      ((d.representative n).pair (Trip.extra p s k n)) x →
      d.observed hs k y = d.observed hs k x := by
  filter_upwards [d.convertible hs k n,read_clock hs k] with x hx rx
  filter_upwards [d.convertible hs k n,read_clock hs k] with y hy ry
  intro eq
  change d.returned s k (blocks hs y) = d.returned s k (blocks hs x)
  rw [d.returned_iff,rx,ry]
  apply d.same_iff.mpr
  intro z hz
  have a := hy.1 z hz
  have b := hx.1 z hz
  have eq1 : d.representative n y = d.representative n x := congrArg Prod.fst eq
  have eq2 : Trip.extra p s k n y = Trip.extra p s k n x := congrArg Prod.snd eq
  rw [eq1,eq2] at a
  simpa only [sub_sub_sub_cancel_right] using (d.V s).sub_mem a b

theorem to_fixed (hs : s ∈ p.active) (k n : ℕ) :
    ∀ᵐ x ∂p.atState s, ∀ᵐ y ∂p.atState s, ends p n y = ends p n x →
      ((d.observed hs k).pair (Trip.extra p s k n)) y =
      ((d.observed hs k).pair (Trip.extra p s k n)) x →
      d.representative n y = d.representative n x := by
  have here : ∀ᵐ x ∂p.atState s, p.state x = s :=
    (p.at_iff s).mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [d.convertible hs k n] with x hx
  filter_upwards [d.convertible hs k n,here] with y hy sy
  intro endEq eq
  rw [d.representative_eq n endEq,sy]
  apply d.same_iff.mpr
  intro z hz
  have e : p.state (shift n y) = p.state (shift n x) := congrArg Prod.snd endEq
  have a := hy.2 z hz
  have b := hx.2 z (by rwa [←e])
  have eq1 : d.observed hs k y = d.observed hs k x := congrArg Prod.fst eq
  have eq2 : Trip.extra p s k n y = Trip.extra p s k n x := congrArg Prod.snd eq
  rw [eq1,eq2] at a
  simpa only [sub_sub_sub_cancel_right] using (d.V s).sub_mem a b

end Scheme

end CutOverlaps.History.Junction
end

/-! Similarities over either alphabet. Passing to return products keeps
a genuine future code, its law, all contractions, and their exponent. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

structure Similarities (A E : Type*) [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] where
  ρ : A → ℝ
  f : A → E ≃ᵃ[ℝ] E
  Y : Path A → E
  pos : ∀ a, 0 < ρ a
  small : ∀ a, ρ a < 1
  similarity : ∀ a x y, dist (f a x) (f a y) = ρ a * dist x y
  code : Coded f Y
  causal : Causal Y
  measurable : Measurable Y

namespace Similarities
variable (S : Similarities A E)

theorem multiply (w : List A) (x y : E) :
    dist (points S.f w x) (points S.f w y) = Trip.factor S.ρ w * dist x y := by
  induction w with
  | nil => exact (one_mul _).symm
  | cons a w ih =>
    change dist (S.f a (points S.f w x)) (S.f a (points S.f w y)) =
      (S.ρ a * Trip.factor S.ρ w) * dist x y
    rw [S.similarity,ih,mul_assoc]

def measure (p : Law A) := p.μ.map S.Y

instance probability (p : Law A) : IsProbabilityMeasure (S.measure p) :=
  Measure.isProbabilityMeasure_map S.measurable.aemeasurable

def carrier (p : Law A) := affineSpan ℝ (S.measure p).support

variable [Countable A]

def onTrips (p : Law A) (s : ℕ) : Similarities (Trip p s) E where
  ρ := Trip.ratio S.ρ
  f := Trip.action S.f
  Y := S.Y ∘ Trip.expand
  pos := Trip.ratio_pos S.pos
  small := Trip.ratio_small S.pos S.small
  similarity i x y := by
    simp only [Trip.action,Trip.product_apply]
    exact S.multiply i.word x y
  code := Trip.coded S.code S.causal
  causal := Trip.causal S.causal
  measurable := S.measurable.comp Trip.expand_m

variable [MeasurableSingletonClass A]

theorem trip_measure (hs : s ∈ p.active) :
    (S.onTrips p s).measure (Trip.induced hs) = (p.atState s).map S.Y :=
  Trip.source hs S.measurable S.causal

theorem trip_carrier (hs : s ∈ p.active) :
    (S.onTrips p s).carrier (Trip.induced hs) = p.room S.Y s := by
  rw [carrier,S.trip_measure hs]
  rfl

def stable (p : Law A) (T : Submodule ℝ E) :=
  T ≤ (S.carrier p).direction ∧ ∀ a, direction (S.f a) T = T

theorem trip_plane (hs : s ∈ p.active) (T : Submodule ℝ E) :
    (S.onTrips p s).stable (Trip.induced hs) T ↔
      T ≤ (p.room S.Y s).direction ∧ ∀ w, p.first (p.cell s) w → planes S.f w T = T := by
  rw [stable,S.trip_carrier hs]
  refine and_congr_right fun _ => ⟨fun h w hw => ?_,fun h i => ?_⟩
  · exact (Trip.product_plane S.f w T).symm.trans (h ⟨w,hw⟩)
  exact (Trip.product_plane S.f i.word T).trans (h _ i.occurs)

end Similarities

end CutOverlaps.History.Junction
end

/-! The fixed-time rate of the actual product on endpoint quotients.
Conditioning on more than one symbol is allowed. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {B : Set (Path A)} {a : ℕ} {c : ℝ}

theorem lower_free (m : MeasurableSet B) (live : p.μ B ≠ 0) (small : c < d.rate) :
    let ν := ProbabilityTheory.cond p.μ B
    ∀ᶠ n : ℕ in atTop, c < d.free ν n / n := by
  have pos : 0 < p.μ.real B := ENNReal.toReal_pos live (measure_ne_top _ _)
  let a := p.μ.real B * (d.rate - c)
  have a0 : 0 < a := mul_pos pos (sub_pos.mpr small)
  have lim := (tendsto_const_nhds (x := bits (p.μ.real B))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [d.upper_expense m.compl (show d.rate < d.rate + a from
    lt_add_of_pos_right _ a0),lim.eventually (gt_mem_nhds a0),
    eventually_gt_atTop (0:ℕ)] with n le h hn
  have sub : d.rate ≤ p.μ.real B * d.expense B n + p.μ.real Bᶜ * (d.rate + a) :=
    (d.split_price m hn).trans (add_le_add le_rfl le)
  by_contra! bad
  have less : p.μ.real B * d.expense B n < p.μ.real B * (c+a) :=
    mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt bad h) pos
  have e : p.μ.real B * (c+a) + p.μ.real Bᶜ * (d.rate+a) = d.rate := by
    rw [measureReal_compl m,probReal_univ]
    unfold a
    ring
  exact sub.not_gt ((add_lt_add_left less _).trans_eq e)

theorem free_rate (m : MeasurableSet B) (live : p.μ B ≠ 0) :
    Tendsto (fun n : ℕ => d.free (ProbabilityTheory.cond p.μ B) n / n)
      atTop (𝓝 d.rate) :=
  tendsto_order.2 ⟨fun _ => d.lower_free m live,fun _ => d.upper_free m live⟩

theorem fixed_rate (m : MeasurableSet B) (live : p.μ B ≠ 0) :
    Tendsto (fun n : ℕ => d.charge (ProbabilityTheory.cond p.μ B) n / n)
      atTop (𝓝 d.rate) := by
  have lim := (d.free_rate m live).sub (d.gap m live)
  simpa only [sub_sub_cancel,sub_zero] using lim

theorem unconditioned :
    Tendsto (fun n : ℕ => d.charge p.μ n / n) atTop (𝓝 d.rate) := by
  simpa only [ProbabilityTheory.cond_univ] using d.fixed_rate
    (B := univ) MeasurableSet.univ (by simp)

end Scheme

end CutOverlaps.History.Junction
end

/-! Comparison at arbitrary deterministic times. The error term uses
only the expected number of unmatched letters and a fixed overhead. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

open Trip

def returnH (hs : s ∈ p.active) (k : ℕ) :=
  Report.H (induced hs).μ (d.returned s k)

theorem sandwich (hs : s ∈ p.active) (k n : ℕ) :
    Report.FiniteCost (induced hs).μ (d.returned s k) ∧
    d.charge (p.atState s) n - Trip.allowance p s k n ≤ d.returnH hs k ∧
    d.returnH hs k ≤ d.free (p.atState s) n + Trip.allowance p s k n := by
  haveI := p.at_prob hs
  have c := (Report.uniform (p.atState s) (d.representative n)).1
  obtain ⟨i,a⟩ := extra_price hs k n
  obtain ⟨ci,b⟩ := Report.combined c i
  obtain ⟨cost,upper⟩ := Report.finer ci (d.to_return hs k n)
  obtain ⟨ii,b'⟩ := Report.combined cost i
  have lower := Report.conditional_finer ii c (d.to_fixed hs k n)
  have mp := preserve_blocks hs
  have eq : d.returnH hs k = Report.H (p.atState s) (d.observed hs k) :=
    (Report.h_pull mp _).symm
  rw [eq]
  refine ⟨?_,sub_le_iff_le_add.mpr (lower.trans (b'.trans (add_le_add le_rfl a))),
    upper.trans (b.trans (add_le_add le_rfl a))⟩
  have same : Report.info (p.atState s) (d.observed hs k) =
      Report.info (induced hs).μ (d.returned s k) ∘ blocks hs :=
    funext (Report.info_pull mp _)
  unfold Report.FiniteCost at cost
  rw [same] at cost
  exact (integrable_map_measure (Report.info_m (induced hs).μ
    (d.returned s k)).aestronglyMeasurable mp.measurable.aemeasurable).mpr cost

end Scheme

end CutOverlaps.History.Junction
end

/-! Deterministic versus induced entropy, with the length normalization
of the compatible quotient theorem. The induced rate is proved directly,
including existence and finite block information. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

open Trip

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem reindex (hs : s ∈ p.active) {f : ℕ → ℝ} {r : ℝ}
    (lim : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ => f (Trip.target p s k) / k) atTop (𝓝 (r * Trip.scale p s)) := by
  apply ((lim.comp (Trip.unbounded hs)).mul (Trip.speed hs)).congr'
  filter_upwards [(Trip.unbounded hs).eventually (eventually_gt_atTop (0:ℕ))] with k hk
  change f (Trip.target p s k) / (Trip.target p s k) * ((Trip.target p s k:ℝ) / k) = _
  rw [←mul_div_assoc,div_mul_cancel₀ _ (by positivity : (Trip.target p s k:ℝ) ≠ 0)]

theorem return_rate (hs : s ∈ p.active) :
    Tendsto (fun k : ℕ => d.returnH hs k / k) atTop (𝓝 (d.rate * Trip.scale p s)) := by
  have hi := (reindex hs (d.free_rate (p.cell_m s) hs)).add (Trip.extra_limit hs)
  have lo := (reindex hs (d.fixed_rate (p.cell_m s) hs)).sub (Trip.extra_limit hs)
  rw [add_zero] at hi
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro k
    dsimp only
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (d.sandwich hs k _).2.1 (Nat.cast_nonneg _)
  intro k
  dsimp only
  rw [←add_div]
  exact div_le_div_of_nonneg_right (d.sandwich hs k _).2.2 (Nat.cast_nonneg _)

theorem normalized (hs : s ∈ p.active) :
    Tendsto (fun k : ℕ => p.μ.real (p.cell s) * (d.returnH hs k / k))
      atTop (𝓝 d.rate) := by
  have h := (d.return_rate hs).const_mul (p.μ.real (p.cell s))
  have pos : 0 < p.μ.real (p.cell s) := ENNReal.toReal_pos hs (measure_ne_top _ _)
  rwa [Trip.scale,mul_left_comm,mul_inv_cancel₀ pos.ne',mul_one] at h

theorem entropy_rates (hs : s ∈ p.active) :
    (∀ B : Set (Path A), MeasurableSet B → p.μ B ≠ 0 →
      Tendsto (fun n : ℕ => d.charge (ProbabilityTheory.cond p.μ B) n / n)
        atTop (𝓝 d.rate)) ∧
    (∀ k : ℕ, Report.FiniteCost (induced hs).μ (d.returned s k)) ∧
    (∃ R : ℝ, Tendsto (fun k : ℕ => d.returnH hs k / k) atTop (𝓝 R) ∧
      d.rate = p.μ.real (p.cell s) * R) := by
  refine ⟨fun _ m live => d.fixed_rate m live,fun k => (d.sandwich hs k 0).1,
    _,d.return_rate hs,?_⟩
  exact tendsto_nhds_unique (d.normalized hs)
    ((d.return_rate hs).const_mul (p.μ.real (p.cell s)))

end Scheme

end CutOverlaps.History.Junction
end

/-! The ordinary entropy problem on a countable alphabet can use a
canonical representative chosen among lists of that alphabet. Its
equality test compares actual maps on the affine span of the law. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Similarities
variable (S : Similarities A E)

def projection (T : Submodule ℝ E) (w : List A) (z : E) : E ⧸ T :=
  Submodule.Quotient.mk (points S.f w z)

def agrees (L : AffineSubspace ℝ E) (T : Submodule ℝ E) (u v : List A) :=
  ∀ z ∈ L, points S.f u z - points S.f v z ∈ T

def restrictMap (L : AffineSubspace ℝ E) (T : Submodule ℝ E) (w : List A)
    (z : {z : E // z ∈ L}) := S.projection T w z.val

def select (L : AffineSubspace ℝ E) (T : Submodule ℝ E) (w : List A) :=
  (Quotient.mk (Setoid.ker (S.restrictMap L T)) w).out

theorem select_iff (L : AffineSubspace ℝ E) (T : Submodule ℝ E) (u v : List A) :
    S.select L T u = S.select L T v ↔ S.agrees L T u v := by
  have e : S.restrictMap L T u = S.restrictMap L T v ↔ S.agrees L T u v :=
    ⟨fun h z hz => (Submodule.Quotient.eq _).mp (congrFun h ⟨z,hz⟩),
      fun h => funext fun z => (Submodule.Quotient.eq _).mpr (h _ z.property)⟩
  rw [←e]
  constructor
  · intro h
    have b := congrArg (Quotient.mk (Setoid.ker (S.restrictMap L T))) h
    unfold select at b
    rw [Quotient.out_eq,Quotient.out_eq] at b
    exact Quotient.exact b
  exact fun h => congrArg Quotient.out (Quotient.sound
    (s := Setoid.ker (S.restrictMap L T)) h)

variable [Countable A] [MeasurableSingletonClass A]

def observable (p : Law A) (T : Submodule ℝ E) (k : ℕ) : Report (Path A) (List A) where
  read u := S.select (S.carrier p) T (chunk k u)
  row w := chunk_m _ (fun z => S.select (S.carrier p) T z = w)

theorem observe_eq (p : Law A) (T : Submodule ℝ E) (k : ℕ) (x y : Path A) :
    S.observable p T k x = S.observable p T k y ↔
      S.agrees (S.carrier p) T (chunk k x) (chunk k y) :=
  S.select_iff _ _ _ _

def entropy (p : Law A) (T : Submodule ℝ E) (k : ℕ) :=
  Report.H p.μ (S.observable p T k) * Real.log 2

def speed (p : Law A) (T : Submodule ℝ E) :=
  limUnder atTop (fun k : ℕ => S.entropy p T k / k)

omit [MeasurableSingletonClass A] in
theorem expand_product (w : List (Trip p s)) (z : E) :
    points (S.onTrips p s).f w z = points S.f (Trip.serial w) z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Trip.product S.f a.word (points (S.onTrips p s).f w z) =
      points S.f (a.word ++ Trip.serial w) z
    rw [ih,Trip.product_apply]
    exact (move_append _ _ _ _).symm

end Similarities

end CutOverlaps.History.Junction
end
