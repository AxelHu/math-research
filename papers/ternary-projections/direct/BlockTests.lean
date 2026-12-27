import TriadicBase

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Cells Dyadic Line

namespace Isolation
namespace Direct

/-! ## Costs for independently tested blocks -/

section Observations

variable {k : ℕ} (R : Word Digit k → Word Digit k → Prop)

/-- This test can depend on both the reference word and the new word. -/
def hitMass (w : Word Digit k) := source.law.real (prefixEvent (R w))

def hitBits (x : Path Digit) :=
  bits (hitMass R (block 0 k x))

def packet (k i : ℕ) (x : Path Digit) := block (i*k) k x

def passes (m : ℕ) (x : Path Digit) : Set (Path Digit) :=
  {y | ∀ i < m, R (packet k i x) (packet k i y)}

theorem packet_shift (k i : ℕ) (x : Path Digit) :
    block 0 k ((shift (k:ℤ))^[i] x) = packet k i x := by
  rw [shift_iterate]
  funext j
  simp [packet,MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,add_comm]

theorem passes_measurable (m : ℕ) (x : Path Digit) :
    MeasurableSet (passes R m x) := by
  unfold passes
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_block (i*k) k (Set.toFinite {w | R (packet k i x) w}).measurableSet

theorem one_step (m : ℕ) (x : Path Digit) :
    source.law.real (passes R (m+1) x) =
      source.law.real (passes R m x) * hitMass R (packet k m x) := by
  let B := prefixEvent (R (packet k m x))
  let T := shift (A:=Digit) (↑(m*k) : ℤ)
  have mB : MeasurableSet B := prefix_measurable _
  have eq : source.law.real (T ⁻¹' B) = source.law.real B := by
    rw [measureReal_def,←Measure.map_apply (measurable_shift _) mB,source.stationary]
    rfl
  have pre : splice (↑(m*k) : ℤ) ⁻¹' passes R (m+1) x = passes R m x ×ˢ (T ⁻¹' B) := by
    ext ⟨y,z⟩
    have first (i : ℕ) (hi : i < m) :
        packet k i (splice (m*k : ℕ) (y,z)) = packet k i y :=
      inside_prefix ((Nat.succ_mul i k) ▸ Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))
        (before_splice (m*k) y z)
    have last : packet k m (splice (m*k : ℕ) (y,z)) = block 0 k (T z) := by
      rw [packet,after_splice]
      funext j
      simp [T,MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,add_comm]
    change (∀ i < m+1, R (packet k i x) (packet k i (splice (m*k : ℕ) (y,z)))) ↔
      (∀ i < m, R (packet k i x) (packet k i y)) ∧ R (packet k m x) (block 0 k (T z))
    rw [Nat.forall_lt_succ_right,last]
    exact and_congr_left fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [first i hi]
  have iid : MobiusOverlaps.Cuts.joint source.law (m*k : ℕ) = source.law := Line.independent_splice coin _
  conv_lhs => rw [←iid]
  rw [measureReal_def,MobiusOverlaps.Cuts.joint,Measure.map_apply (measurable_splice _) (passes_measurable R _ _),pre]
  exact (measureReal_prod_prod _ _).trans (congrArg (source.law.real (passes R m x) * ·) eq)

theorem hitMass_pos (refl : ∀ w, R w w) (w : Word Digit k) : 0 < hitMass R w := by
  have h : 0 < source.law.real (cylinder 0 w) := by rw [Scalar.fair_word]; positivity
  apply h.trans_le
  refine measureReal_mono ?_
  intro y hy
  exact (show block 0 k y = w from hy).symm ▸ refl w

theorem cost_of_tests (refl : ∀ w, R w w) (m : ℕ) (x : Path Digit) :
    0 < source.law.real (passes R m x) ∧
      bits (source.law.real (passes R m x)) = Drift.total (shift (k:ℤ)) (hitBits R) m x := by
  induction m with
  | zero =>
    have eq : passes R 0 x = univ := by ext; simp [passes]
    simp [eq,Drift.total,bits]
  | succ m ih =>
    rw [one_step]
    have b := hitMass_pos R refl (packet k m x)
    refine ⟨mul_pos ih.1 b,?_⟩
    rw [Drift.total,Finset.sum_range_succ,← Drift.total,← ih.2,hitBits,packet_shift]
    unfold bits
    rw [Real.log_mul ih.1.ne' b.ne',neg_add,add_div]

/-- The average information of a successful test at one block. -/
def expected :=
  ∑ w, (Fintype.card (Word Digit k):ℝ)⁻¹ * bits (hitMass R w)

theorem test_mass (w : Word Digit k) :
    hitMass R w = ∑ v, if R w v then (Fintype.card (Word Digit k):ℝ)⁻¹ else 0 := by
  let t := Finset.univ.filter (R w)
  have e : prefixEvent (R w) = {y | block 0 k y ∈ t} := by
    ext y
    change R w (block 0 k y) ↔ block 0 k y ∈ t
    simp [t]
  have prob (v : Word Digit k) : wordProb source v = (1/4:ℝ)^k :=
    (Iid.probability coin v).trans (word_mass v)
  rw [hitMass,e,← mass_words source]
  simp only [t,Finset.sum_filter,word_weight,prob]

theorem test_mean :
    ∫ x, hitBits R x ∂source.law = expected R := by
  let g := fun w => bits (hitMass R w)
  change (∫ x, g (block 0 k x) ∂Line.independent coin) = _
  rw [Iid.average coin k g]
  simp only [word_mass,g,expected,word_weight]

theorem test_limit (hk : 0 < k) (refl : ∀ w, R w w) :
    ∀ᵐ x ∂source.law, Tendsto (fun m : ℕ => bits (source.law.real (passes R m x)) / m)
      atTop (𝓝 (expected R)) := by
  let g := fun w => bits (hitMass R w)
  have mf : Measurable (hitBits R) :=
    (measurable_of_finite g).comp (measurable_block 0 k)
  obtain ⟨C,hC⟩ := (Set.finite_range g).bddAbove
  have upper (x : Path Digit) : hitBits R x ≤ C := hC (mem_range_self _)
  have lower (x : Path Digit) : 0 ≤ hitBits R x :=
    bits_nonneg measureReal_nonneg measureReal_le_one
  have it : Integrable (hitBits R) source.law :=
    Integrable.of_bound mf.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (lower x)]
      exact upper x)
  have erg := source.ergodic (b := (k:ℤ)) (by omega)
  have e (m : ℕ) (x : Path Digit) := (cost_of_tests R refl m x).2
  simp only [e,← test_mean]
  exact Information.almost_limit
    (fun _ => Drift.point_lower erg mf it upper)
    (fun _ => Drift.point_upper erg mf it lower)

def exactTest {T : Type} (f : Word Digit k → T) (w v : Word Digit k) : Prop :=
  f v = f w

theorem exact_mean {T : Type} (f : Word Digit k → T) :
    expected (exactTest f) = info f := by
  simp only [expected,info,test_mass,exactTest,atom]
  rfl

end Observations
/-! ## A list of possible labels costs at most its logarithm

Reciprocals of the label mass give total weight one on each occupied
fiber. The column condition is on labels, with no restriction on the
number of words that represent a given label.
-/

section Lists
variable {A B : Type} [Fintype A]

theorem fiber_budget (f : A → B) (t : B) :
    (∑ w, if f w = t then (Fintype.card A : ℝ)⁻¹ / atom f w else 0) ≤ 1 := by
  calc
    _ = probability f t / probability f t := by
      conv_rhs =>
        lhs
        unfold probability
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : f w = t
      · rw [if_pos h,if_pos h,← h]
        rfl
      rw [if_neg h,if_neg h,zero_div]
    _ ≤ 1 := div_self_le_one _

theorem list_budget (f : A → B) (P : A → Prop)
    (L : Finset B) (cover : ∀ w, P w → f w ∈ L) :
    (∑ w, if P w then (Fintype.card A : ℝ)⁻¹ / atom f w else 0) ≤ L.card := by
  let g := fun w => (Fintype.card A : ℝ)⁻¹ / atom f w
  have nn (w : A) : 0 ≤ g w := div_nonneg (by positivity) (atom_pos f w).le
  calc
    _ ≤ ∑ w, ∑ t ∈ L, if f w = t then g w else 0 := by
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases h : P w
      · simp [h,cover w h,g]
      rw [if_neg h]
      exact Finset.sum_nonneg fun _ _ => by split; exacts [nn w,le_rfl]
    _ ≤ ∑ _t ∈ L, (1:ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun t _ => fiber_budget f t
    _ = _ := by simp
end Lists

section Entropy
variable {k : ℕ} {B : Type} (f : Word Digit k → B) (R : Word Digit k → Word Digit k → Prop)
    {N : ℕ} (lists : ∀ v, ∃ L : Finset B, L.card ≤ N ∧ ∀ w, R w v → f w ∈ L)

include lists

theorem average_ratio :
    (∑ w, (Fintype.card (Word Digit k):ℝ)⁻¹ * (hitMass R w / atom f w)) ≤ N := by
  let a := (Fintype.card (Word Digit k):ℝ)⁻¹
  have one : (∑ _w : Word Digit k, a) = 1 := by simp [a]
  have each (v : Word Digit k) :
      (∑ w, if R w v then a / atom f w else 0) ≤ (N : ℝ) := by
    obtain ⟨L,h,cover⟩ := lists v
    exact (list_budget f (fun w => R w v) L cover).trans (by exact_mod_cast h)
  calc
    _ = ∑ v, a * (∑ w, if R w v then a / atom f w else 0) := by
      simp only [test_mass,Finset.sum_div,Finset.mul_sum,ite_div,zero_div]
      rw [Finset.sum_comm]
    _ ≤ ∑ _v : Word Digit k, a * N :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (each v) (by unfold a; positivity)
    _ = _ := by rw [← Finset.sum_mul,one,one_mul]

theorem list_entropy (refl : ∀ w, R w w) (hN : 0 < N) :
    info f - logSize N ≤ expected R := by
  let a := (Fintype.card (Word Digit k):ℝ)⁻¹
  have one : (∑ _w : Word Digit k, a) = 1 := by simp [a]
  have hn : 0 < (N : ℝ) := by positivity
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have step (w : Word Digit k) :
      (bits (atom f w) - logSize N - bits (hitMass R w)) * Real.log 2 ≤
        hitMass R w / atom f w / N - 1 := by
    have p := atom_pos f w
    have q := hitMass_pos R refl w
    have h := Real.log_le_sub_one_of_pos (div_pos (div_pos q p) hn)
    rw [Real.log_div (div_pos q p).ne' hn.ne',Real.log_div q.ne' p.ne'] at h
    rw [bits,logSize,bits,sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne',
      div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ ht.ne']
    linarith only [h]
  have b := average_ratio f R lists
  change (∑ w, a * (hitMass R w / atom f w)) ≤ _ at b
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ ht
  calc
    _ = ∑ w, a * ((bits (atom f w) - logSize N - bits (hitMass R w)) * Real.log 2) := by
      simp only [← mul_assoc,mul_sub,← Finset.sum_mul,Finset.sum_sub_distrib,one,one_mul]
      rfl
    _ ≤ ∑ w, a * (hitMass R w / atom f w / N - 1) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (step w) (by unfold a; positivity)
    _ ≤ 0 := by
      simp only [mul_sub,mul_one,mul_div_assoc',Finset.sum_sub_distrib,one]
      rw [← Finset.sum_div,sub_nonpos,div_le_iff₀ hn,one_mul]
      simpa only [mul_div_assoc'] using b

end Entropy

def reading (p q : ℤ) (k : ℕ) (w : Word Digit k) := label p q (reversed k w)

theorem reading_info_full (p q : ℤ) (k : ℕ) :
    info (reading p q k) = blockCost p q k :=
  transport (reversed k) (reading p q k) (label p q) (by intros; rfl)

theorem raw_step (p q : ℤ) (k i : ℕ) (x : Path Digit) :
    raw p q ((i+1)*k) x = 3^k * raw p q (i*k) x + reading p q k (packet k i x) := by
  have ex : reading p q k (packet k i x) = raw p q k (shift (i*k:ℕ) x) := by
    rw [← packet_shift,shift_iterate,← Nat.cast_mul]
    exact label_value _ _ _ _
  have e (j : Bit) :
      (fun u : ℕ => col x j (i*k+u)) = col (shift (i*k:ℕ) x) j := by
    funext u
    simp [col,MobiusOverlaps.Cuts.shift,add_comm]
  rw [ex,Nat.succ_mul]
  unfold raw
  rw [encode_append,encode_append,e,e]
  push_cast
  ring

def radius (p q : ℤ) (n : ℕ) := (margin p q:ℝ) / 3^n

theorem radius_pos (p q : ℤ) (n : ℕ) : 0 < radius p q n :=
  div_pos (Nat.cast_pos.mpr (margin_pos p q)) (by positivity)

theorem tail_dist (p q : ℤ) (x y : Path Digit) :
    |value p q y - value p q x| < (margin p q:ℝ) := by
  refine (abs_sub _ _).trans_lt ((add_le_add (bounded p q y) (bounded p q x)).trans_lt ?_)
  unfold margin
  push_cast
  linarith

theorem exact_inside (p q : ℤ) (k m : ℕ) (x : Path Digit) :
    passes (exactTest (reading p q k)) m x ⊆
      value p q ⁻¹' Metric.ball (value p q x) (radius p q (m*k)) := by
  intro y hy
  have eq (i : ℕ) (hi : i ≤ m) : raw p q (i*k) y = raw p q (i*k) x := by
    induction i with
    | zero => simp [raw,encode]
    | succ i ih =>
      rw [raw_step,raw_step,ih (by omega),show reading p q k (packet k i y) =
        reading p q k (packet k i x) from hy i hi]
  rw [mem_preimage,Metric.mem_ball,Real.dist_eq,radius,lt_div_iff₀ (by positivity),
    mul_comm,← abs_of_pos (show 0 < (3:ℝ)^(m*k) by positivity),← abs_mul,mul_sub,
    split_value,split_value,eq m le_rfl,add_sub_add_left_eq_sub]
  exact tail_dist _ _ _ _

def boundary (p q : ℤ) := Finset.Icc (-2*(margin p q:ℤ)) (2*(margin p q:ℤ))

theorem near_ends (p q : ℤ) (x y : Path Digit) {n i : ℕ} (hi : i ≤ n)
    (hy : value p q y ∈ Metric.ball (value p q x) (radius p q n)) :
    raw p q i y - raw p q i x ∈ boundary p q := by
  have a : |(3:ℝ)^i * (value p q y - value p q x)| < (margin p q:ℝ) := by
    rw [Metric.mem_ball,Real.dist_eq,radius,lt_div_iff₀ (by positivity),mul_comm] at hy
    rw [abs_mul,abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hi) (abs_nonneg _)) hy
  rw [mul_sub,split_value,split_value,abs_lt] at a
  have b := abs_lt.mp (tail_dist p q (shift i x) (shift i y))
  rw [boundary,Finset.mem_Icc]
  constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith

/-- The two integer discrepancies are constrained separately. This
relaxation restores independence between the tests in different blocks. -/
def nearby (p q : ℤ) (k : ℕ) (w v : Word Digit k) : Prop :=
  ∃ d ∈ boundary p q, ∃ e ∈ boundary p q,
    reading p q k v = reading p q k w + e - 3^k * d

theorem nearby_refl (p q : ℤ) (k : ℕ) (w : Word Digit k) : nearby p q k w w := by
  have hz : (0:ℤ) ∈ boundary p q := by rw [boundary,Finset.mem_Icc]; omega
  exact ⟨0,hz,0,hz,by ring⟩

theorem inside_nearby (p q : ℤ) (k m : ℕ) (x : Path Digit) :
    value p q ⁻¹' Metric.ball (value p q x) (radius p q (m*k)) ⊆
      passes (nearby p q k) m x := by
  intro y hy i hi
  refine ⟨_,near_ends p q x y (Nat.mul_le_mul_right k hi.le) hy,
    _,near_ends p q x y (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)) hy,?_⟩
  rw [raw_step,raw_step]
  ring

def slots (p q : ℤ) := (boundary p q).card ^ 2

theorem nearby_mean (p q : ℤ) (k : ℕ) :
    blockCost p q k - logSize (slots p q) ≤ expected (nearby p q k) := by
  have hz : (0:ℤ) ∈ boundary p q := by rw [boundary,Finset.mem_Icc]; omega
  have hp : 0 < slots p q := pow_pos (Finset.card_pos.mpr ⟨_,hz⟩) _
  rw [← reading_info_full]
  refine list_entropy _ _ ?_ (nearby_refl _ _ _) hp
  intro v
  let L := (boundary p q) ×ˢ (boundary p q)
  let t (de : ℤ × ℤ) := reading p q k v - de.2 + 3^k * de.1
  refine ⟨L.image t,Finset.card_image_le.trans (by simp [L,slots,pow_two]),?_⟩
  rintro w ⟨d,hd,e,he,h⟩
  exact Finset.mem_image.mpr ⟨(d,e),Finset.mem_product.mpr ⟨hd,he⟩,
    by dsimp [t]; rw [h]; ring⟩

theorem net_rate (p q : ℤ) :
    Tendsto (fun k : ℕ => (blockCost p q k - logSize (slots p q)) / (k*exponent))
      atTop (𝓝 (limitD p q)) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ) * exponent) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const exponent_pos
  simpa only [sub_div,sub_zero] using (rate p q).sub
    ((tendsto_const_nhds (x := logSize (slots p q))).div_atTop h)

theorem margin_nn (p q : ℤ) : 0 ≤ logSize (margin p q) :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (margin_pos p q))) log_two_pos.le

theorem bits_radius (p q : ℤ) (k m : ℕ) :
    bits (radius p q (m*k)) = m * (k*exponent) - logSize (margin p q) := by
  have h : 0 < (margin p q:ℝ) := Nat.cast_pos.mpr (margin_pos p q)
  rw [bits,radius,Real.log_div h.ne' (by positivity),Real.log_pow,Nat.cast_mul,logSize,exponent]
  ring

theorem dyadic_between (p q : ℤ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    let m := depth (logSize (margin p q)) (k*exponent) n
    radius p q ((m+1)*k) ≤ period n ∧ period n ≤ radius p q (m*k) := by
  intro m
  have h := depth_bounds (margin_nn p q) (block_exponent_pos hk) n
  refine ⟨radius_order (radius_pos _ _ _) (period_pos _) ?_,
    radius_order (period_pos _) (radius_pos _ _ _) ?_⟩
  · rw [bits_radius,bits_period,Nat.cast_add,Nat.cast_one]
    unfold m
    linarith only [h.2]
  rw [bits_radius,bits_period]
  unfold m
  linarith only [h.1]

/-! ## Exact dimensionality from disjoint block tests

A fixed block length gives one pointwise inequality in each direction.
We let that length tend to infinity only after applying the ergodic
theorem. In particular no almost-sure estimate uniform over an
uncountable family of directions is required.
-/

def mass (p q : ℤ) (n : ℕ) (x : Path Digit) :=
  (Scalar.imageLaw p q).real (Metric.ball (value p q x) (period n))

theorem ball_cost (p q : ℤ) {k : ℕ} (hk : 0 < k) (n : ℕ) (x : Path Digit) :
    let m := depth (logSize (margin p q)) (k*exponent) n
    0 < mass p q n x ∧
    bits (source.law.real (passes (nearby p q k) m x)) ≤ bits (mass p q n x) ∧
    bits (mass p q n x) ≤ bits (source.law.real (passes (exactTest (reading p q k)) (m+1) x)) := by
  intro m
  have br := dyadic_between p q hk n
  have high : mass p q n x ≤ source.law.real (passes (nearby p q k) m x) := by
    change (source.law.map (value p q)).real _ ≤ _
    simp only [measureReal_def,Measure.map_apply (value_measurable p q) measurableSet_ball]
    exact measureReal_mono ((preimage_mono (Metric.ball_subset_ball br.2)).trans
      (inside_nearby p q k m x))
  have low : source.law.real (passes (exactTest (reading p q k)) (m+1) x) ≤ mass p q n x := by
    change _ ≤ (source.law.map (value p q)).real _
    simp only [measureReal_def,Measure.map_apply (value_measurable p q) measurableSet_ball]
    exact measureReal_mono ((exact_inside p q k (m+1) x).trans
      (preimage_mono (Metric.ball_subset_ball br.1)))
  have live := (cost_of_tests (exactTest (reading p q k)) (fun _ => rfl) (m+1) x).1
  exact ⟨live.trans_le low,Cells.bit_order (live.trans_le low) high,Cells.bit_order live low⟩

theorem point_lower (p q : ℤ) {t : ℝ} (ht : t < limitD p q) :
    ∀ᵐ x ∂source.law, ∀ᶠ n : ℕ in atTop, n*t ≤ bits (mass p q n x) := by
  obtain ⟨k,hk,good⟩ := ((eventually_gt_atTop 0).and
    ((net_rate p q).eventually (lt_mem_nhds ht))).exists
  have lt : t < expected (nearby p q k) / (k*exponent) :=
    lt_of_lt_of_le good (div_le_div_of_nonneg_right (nearby_mean p q k) (block_exponent_pos hk).le)
  filter_upwards [test_limit (nearby p q k) hk (nearby_refl p q k)] with x hx
  have conv := change_scale (margin_nn p q) (block_exponent_pos hk)
    (f := fun m => bits (source.law.real (passes (nearby p q k) m x))) hx 0
  filter_upwards [eventually_gt_atTop 0,conv.eventually (lt_mem_nhds lt)] with n hn h
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp h).le.trans (ball_cost p q hk n x).2.1

theorem point_upper (p q : ℤ) {t : ℝ} (ht : limitD p q < t) :
    ∀ᵐ x ∂source.law, ∀ᶠ n : ℕ in atTop, bits (mass p q n x) ≤ n*t := by
  obtain ⟨k,hk,good⟩ := ((eventually_gt_atTop 0).and
    ((rate p q).eventually (gt_mem_nhds ht))).exists
  have gt : expected (exactTest (reading p q k)) / (k*exponent) < t := by
    rw [exact_mean,reading_info_full]
    exact good
  filter_upwards [test_limit (exactTest (reading p q k)) hk (fun _ => rfl)] with x hx
  have conv := change_scale (margin_nn p q) (block_exponent_pos hk)
    (f := fun m => bits (source.law.real (passes (exactTest (reading p q k)) m x))) hx 1
  filter_upwards [eventually_gt_atTop 0,conv.eventually (gt_mem_nhds gt)] with n hn h
  rw [mul_comm]
  exact (ball_cost p q hk n x).2.2.trans ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp h).le

/-- The result also holds when both integers are zero. -/
theorem dimension_from_blocks (p q : ℤ) :
    Ball.Hausdorff (Scalar.imageLaw p q) (limitD p q) := by
  haveI : IsProbabilityMeasure (Scalar.imageLaw p q) :=
    Measure.isProbabilityMeasure_map (value_measurable p q).aemeasurable
  apply Ball.hausdorff _ (limitD_nn p q)
  apply (ae_map_iff (value_measurable p q).aemeasurable
    (Ball.measurable_dyadic (Scalar.imageLaw p q) (limitD p q))).mpr
  have conv := Information.almost_limit (F := fun n x => bits (mass p q n x))
    (fun _ => point_lower p q) (fun _ => point_upper p q)
  filter_upwards [conv] with x hx
  exact ⟨fun n => (ball_cost p q (k:=1) (by decide) n x).1,hx⟩

theorem scalar_dimension (p q : ℤ) :
    Scalar.dimension p q = limitD p q := by
  rw [Scalar.dimension,(dimension_from_blocks p q).lower,ENNReal.toReal_ofReal (limitD_nn p q)]

/-- The dimension input of the paper, with the minimum evaluated.
Both full labels and residues give the Hausdorff dimension of the
scalar law. This includes negative directions, the axes and the zero map. -/
theorem direct_input (p q : ℤ) :
    Ball.Hausdorff (Scalar.imageLaw p q) (Scalar.dimension p q) ∧
    Scalar.dimension p q ≤ 1 ∧
    Tendsto (fun n : ℕ => blockCost p q n / (n * exponent)) atTop (𝓝 (Scalar.dimension p q)) ∧
    Tendsto (fun n : ℕ => residueCost p q n / (n * exponent)) atTop (𝓝 (Scalar.dimension p q)) := by
  rw [scalar_dimension]
  exact ⟨dimension_from_blocks p q,limitD_le_one p q,rate p q,residue_rate p q⟩


end Direct
end Isolation
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
