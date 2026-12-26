import CutOverlaps.ConformalCovering
import CutOverlaps.ConformalDuality
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Pi.Interval

/-! Real-resolution dyadic grids, in arbitrary linear coordinates.
A ball of radius C times the mesh meets a bounded number of cells. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

def mesh (t : ℝ) := (2:ℝ)^(-t)

theorem mesh_pos (t : ℝ) : 0 < mesh t := by unfold mesh; positivity

theorem mesh_small (ht : 0 < t) : mesh t < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht)

theorem mesh_cancel (t : ℝ) : (2:ℝ)^t * mesh t = 1 := by
  rw [mesh,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),mul_inv_cancel₀ (by positivity)]

theorem mesh_bits (t : ℝ) : bits (mesh t) = t := by
  rw [mesh,bits,Real.log_rpow (by norm_num : (0:ℝ)<2)]
  have nz := log_two_pos.ne'
  field_simp

abbrev Axes (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) :=
  E ≃L[ℝ] (Fin d → ℝ)

abbrev Tag (d : ℕ) := Fin d → ℤ

def offsets (d : ℕ) (R : ℝ) : Finset (Tag d) :=
  Finset.Icc (fun _ => -((⌈R+1⌉₊:ℕ):ℤ)) (fun _ => (⌈R+1⌉₊:ℕ))

theorem offsets_live (R : ℝ) : (offsets d R).Nonempty :=
  ⟨0,Finset.mem_Icc.mpr ⟨fun _ => neg_nonpos.mpr (Int.natCast_nonneg _),
    fun _ => Int.natCast_nonneg _⟩⟩

theorem floors {x y R : ℝ} (h : |x-y| ≤ R) :
    -((⌈R+1⌉₊:ℕ):ℤ) ≤ ⌊x⌋-⌊y⌋ ∧ ⌊x⌋-⌊y⌋ ≤ (⌈R+1⌉₊:ℕ) := by
  have r : R+1 ≤ (⌈R+1⌉₊:ℕ) := Nat.le_ceil _
  constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;>
    linarith only [Int.floor_le x,Int.floor_le y,Int.lt_floor_add_one x,Int.lt_floor_add_one y,
      r,abs_le.mp h]

variable (e : Axes E d)

def tag (t : ℝ) (x : E) : Tag d := fun i => ⌊(2:ℝ)^t * e x i⌋

theorem tag_measurable [MeasurableSpace E] [BorelSpace E] (t : ℝ) :
    Measurable (tag e t) :=
  measurable_pi_lambda _ fun i =>
    (measurable_const.mul ((measurable_pi_apply i).comp e.continuous.measurable)).floor

theorem same_tag {x y : E} (h : tag e t x = tag e t y) :
    dist x y ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * mesh t := by
  have hi : dist (e x) (e y) ≤ mesh t := by
    apply (dist_pi_le_iff (mesh_pos t).le).mpr
    intro i
    rw [Real.dist_eq]
    have a := Int.floor_le ((2:ℝ)^t * e x i)
    have b := Int.floor_le ((2:ℝ)^t * e y i)
    have c := Int.lt_floor_add_one ((2:ℝ)^t * e x i)
    have g := Int.lt_floor_add_one ((2:ℝ)^t * e y i)
    have u : ⌊(2:ℝ)^t * e x i⌋ = ⌊(2:ℝ)^t * e y i⌋ := congrFun h i
    rw [u] at a c
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^t)
    rw [mesh_cancel,←abs_of_pos (by positivity : (0:ℝ)<2^t),←abs_mul]
    exact abs_le.mpr (by constructor <;> linarith)
  have v := e.antilipschitz.le_mul_dist x y
  exact v.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hi dist_nonneg (by positivity))

def neighbours (C : ℝ) := offsets d (‖e.toContinuousLinearMap‖ * C)

theorem different_tags {x y : E} (h : dist x y ≤ C * mesh t) :
    tag e t x - tag e t y ∈ neighbours e C := by
  have u := (e.lipschitz.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg e.toContinuousLinearMap))
  have h' (i : Fin d) : |(2:ℝ)^t * e x i - (2:ℝ)^t * e y i| ≤
      ‖e.toContinuousLinearMap‖ * C := by
    rw [←mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^t),←Real.dist_eq]
    exact (mul_le_mul_of_nonneg_left ((dist_le_pi_dist _ _ i).trans u)
      (by positivity : (0:ℝ)≤2^t)).trans_eq
      (by
        change (2:ℝ)^t * (‖e.toContinuousLinearMap‖ * (C*mesh t)) = _
        linear_combination (‖e.toContinuousLinearMap‖*C) * mesh_cancel t)
  exact Finset.mem_Icc.mpr ⟨fun i => (floors (h' i)).1,fun i => (floors (h' i)).2⟩

end CutOverlaps.Lorentz.Spectrum
end

/-! The intrinsic cap controls the number of cells in any ambient
grid, uniformly in the real resolution. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open DistinctPressure.Pressure.Covers
variable (e : Axes E d) (hK : IsCompact K)

include hK in
theorem tags_finite (t : ℝ) : (tag e t '' K).Finite := by
  obtain ⟨R,b⟩ := hK.bddAbove_image (e.continuous.norm.continuousOn)
  refine (offsets d ((2:ℝ)^t * R)).finite_toSet.subset ?_
  rintro _ ⟨x,hx,rfl⟩
  have bound (i : Fin d) : |(2:ℝ)^t * e x i - 0| ≤ (2:ℝ)^t*R := by
    rw [sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^t),←Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ i).trans (b (mem_image_of_mem _ hx))) (by positivity)
  have each (i : Fin d) := floors (bound i)
  simp only [Int.floor_zero,sub_zero] at each
  exact Finset.mem_Icc.mpr ⟨fun i => (each i).1,fun i => (each i).2⟩

def labels (hK : IsCompact K) (t : ℝ) := (tags_finite e hK t).toFinset

theorem labelled {x : E} (hx : x ∈ K) (t : ℝ) : tag e t x ∈ labels e hK t :=
  (Set.Finite.mem_toFinset (tags_finite e hK t)).mpr (mem_image_of_mem _ hx)

def neighbourhood (C : ℝ) (y : Tag d) := (neighbours e C).image (fun a => a+y)

theorem nearby {x y : E} (h : dist x y ≤ C*mesh t) :
    tag e t x ∈ neighbourhood e C (tag e t y) :=
  Finset.mem_image.mpr ⟨_,different_tags e h,sub_add_cancel _ _⟩

theorem near_size (C : ℝ) (y : Tag d) :
    (neighbourhood e C y).card ≤ (neighbours e C).card := Finset.card_image_le

theorem count_cells {k : ℝ} (cap : Uniform K k) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → ((labels e hK t).card : ℝ) * mesh t ^ k ≤ B := by
  obtain ⟨D,b⟩ := cap
  let Q := (neighbours e 1).card
  refine ⟨max 1 (Q * D),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro t ht
  let r : ℝ≥0 := ⟨mesh t,(mesh_pos t).le⟩
  obtain ⟨V,hV,h⟩ := (b r (mesh_pos t) (mesh_small ht)).centers
  let W (x : E) := neighbourhood e 1 (tag e t x)
  have sub : labels e hK t ⊆ V.biUnion W := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (Set.Finite.mem_toFinset (tags_finite e hK t)).mp hz
    obtain ⟨y,hy,g⟩ := mem_iUnion₂.mp (hV.subset_iUnion_closedBall hx)
    exact Finset.mem_biUnion.mpr ⟨y,hy,nearby e (by rw [one_mul]; exact mem_closedBall.mp g)⟩
  have num : (labels e hK t).card ≤ V.card*Q := by
    refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
    simpa only [Finset.sum_const,smul_eq_mul] using
      Finset.sum_le_sum (s := V) fun x _ => near_size e 1 (tag e t x)
  have card : ((labels e hK t).card : ℝ) ≤ V.card*(Q:ℝ) := by exact_mod_cast num
  have bound := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg Q)
  change (Q:ℝ)*(V.card*(mesh t)^k) ≤ _ at bound
  exact (mul_le_mul_of_nonneg_right card (Real.rpow_nonneg (mesh_pos t).le k)).trans
    ((show (V.card:ℝ)*Q*mesh t^k ≤ Q*D by linarith only [bound]).trans (le_max_right _ _))

end CutOverlaps.Lorentz.Spectrum
end

/-! Power sums of point-cell probabilities. The sum may include
unoccupied cells of the attractor. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open MeasureTheory
variable {X I : Type*} [MeasurableSpace X] {q r : ℝ}

theorem powers (s : Finset I) (f : I → ℝ) (nn : ∀ i, 0 ≤ f i)
    (hq : 0 < q) (sq : q ≤ 1) : (∑ i ∈ s, f i)^q ≤ ∑ i ∈ s, (f i)^q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (nn _) (Finset.sum_nonneg fun i _ => nn i) hq.le sq).trans
      (add_le_add_right ih _)

theorem interpolate (s : Finset I) (f : I → ℝ) (nn : ∀ i, 0 ≤ f i)
    (hq : 0 < q) (le : q ≤ r) :
    (∑ i ∈ s, (f i)^q)^(r/q) ≤ (s.card:ℝ)^(r/q-1) * ∑ i ∈ s, (f i)^r := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (f := fun i => (f i)^q)
    ((one_le_div hq).mpr le) (fun i _ => Real.rpow_nonneg (nn _) _)
  simp only [←Real.rpow_mul (nn _),mul_div_cancel₀ _ hq.ne'] at h
  exact h

variable (e : Axes E d) (hK : IsCompact K) (μ : Measure X) [IsProbabilityMeasure μ]
    (Y : X → E)

def cell (t : ℝ) (z : Tag d) := μ.real {x | tag e t (Y x) = z}

def energyGrid (q t : ℝ) := ∑ z ∈ labels e hK t, cell e μ Y t z ^ q

def renyi (q t : ℝ) := -bits (energyGrid e hK μ Y q t) / (1-q)

def spectrum (q t : ℝ) := renyi e hK μ Y q t / t

theorem cells_cover (inK : ∀ x, Y x ∈ K) (t : ℝ) :
    1 ≤ ∑ z ∈ labels e hK t, cell e μ Y t z := by
  have sub : univ ⊆ ⋃ z ∈ labels e hK t, {x | tag e t (Y x) = z} :=
    fun x _ => mem_iUnion₂.mpr ⟨_,labelled e hK (inK x) t,rfl⟩
  exact (probReal_univ (μ := μ)).symm.trans_le
    ((measureReal_mono sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le (labels e hK t) (fun z => {x | tag e t (Y x) = z})))

theorem energy_ge (inK : ∀ x, Y x ∈ K) (hq : 0 < q) (sq : q ≤ 1) (t : ℝ) :
    1 ≤ energyGrid e hK μ Y q t := by
  have h := Real.rpow_le_rpow zero_le_one (cells_cover e hK μ Y inK t) hq.le
  rw [Real.one_rpow] at h
  exact h.trans (powers _ _ (fun _ => measureReal_nonneg) hq sq)

omit [IsProbabilityMeasure μ] in
theorem renyi_eq (q t : ℝ) :
    renyi e hK μ Y q t =
      (1-q)⁻¹ * (Real.log (∑ z ∈ labels e hK t,
        (μ.real {x | tag e t (Y x) = z})^q) / Real.log 2) := by
  unfold renyi energyGrid cell bits
  ring

end CutOverlaps.Lorentz.Spectrum
end

/-! Two finite counting lemmas. An event can meet several cells,
and the events need neither be disjoint nor a stopping partition. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open MeasureTheory
variable {X I Z : Type*} [MeasurableSpace X] {q : ℝ}

theorem overlap_sum (s : Finset Z) (v : Finset I) (R : Z → I → Prop)
    (M : ℕ) (bound : ∀ i, (s.filter (fun z => R z i)).card ≤ M)
    (W : I → ℝ) (nn : ∀ i, 0 ≤ W i) :
    (∑ z ∈ s, ∑ i ∈ v.filter (R z), W i) ≤ M * ∑ i ∈ v, W i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound i)) (nn i)

theorem charge_cover [Fintype I] (s : Finset Z) (μ : Measure X)
    [IsProbabilityMeasure μ] (L : X → Z) (V : I → Set X) (R : Z → I → Prop)
    (M : ℕ) (bound : ∀ i, (s.filter (fun z => R z i)).card ≤ M)
    (cover : ∀ x, ∃ i, x ∈ V i ∧ R (L x) i)
    (hq : 0 < q) (sq : q ≤ 1) (a : ℝ) (ha : 0 ≤ a)
    (W : I → ℝ) (nn : ∀ i, 0 ≤ W i)
    (pay : ∀ z i, R z i → (μ.real (V i))^q * a ≤ W i) :
    (∑ z ∈ s, (μ.real {x | L x = z})^q) * a ≤ M * ∑ i, W i := by
  apply le_trans _ (overlap_sum s Finset.univ R M bound W nn)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  let v := Finset.univ.filter (R z)
  have sub : {x | L x = z} ⊆ ⋃ i ∈ v, V i := by
    intro x h
    obtain ⟨i,m,b⟩ := cover x
    rw [show L x = z from h] at b
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,m⟩
  have c := (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le v V)
  have b := (Real.rpow_le_rpow measureReal_nonneg c hq.le).trans
    (powers v _ (fun _ => measureReal_nonneg) hq sq)
  apply (mul_le_mul_of_nonneg_right b ha).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i h => pay z i (Finset.mem_filter.mp h).2

end CutOverlaps.Lorentz.Spectrum
end

/-! A uniform entropy comparison for two orders. The loss in
passing to the smaller order is paid at the intrinsic cap k. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] (e : Axes E d) (hK : IsCompact K)
variable (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → E)
variable {k c u q r B Z s : ℝ}

theorem compare_logs (inK : ∀ x, Y x ∈ K) (hq : 0 < q) (le : q ≤ r) (sq : r < 1)
    (cap : ((labels e hK t).card : ℝ) * mesh t^k ≤ B)
    (bound : energyGrid e hK μ Y r t * mesh t^((1-r)*s) ≤ Z) :
    (r/q)*(-bits (energyGrid e hK μ Y q t)) ≤
      ((r/q-1)*k+(1-r)*s)*t - (r/q-1)*bits B - bits Z := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have live : 0 < ((labels e hK t).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,labelled e hK (inK x) t⟩)
  have ep := one_pos.trans_le (energy_ge e hK μ Y inK hq (le.trans sq.le) t)
  have er := one_pos.trans_le (energy_ge e hK μ Y inK (hq.trans_le le) sq.le t)
  have a := bits_le (mul_pos live (Real.rpow_pos_of_pos (mesh_pos t) _)) cap
  have b := bits_le (mul_pos er (Real.rpow_pos_of_pos (mesh_pos t) _)) bound
  have c := bits_le (Real.rpow_pos_of_pos ep (r/q))
    (interpolate (labels e hK t) (cell e μ Y t) (fun _ => measureReal_nonneg) hq le)
  rw [bits_mul live (Real.rpow_pos_of_pos (mesh_pos t) _),bits_pow (mesh_pos t),mesh_bits] at a
  rw [bits_mul er (Real.rpow_pos_of_pos (mesh_pos t) _),bits_pow (mesh_pos t),mesh_bits] at b
  change bits (((labels e hK t).card : ℝ)^(r/q-1) * energyGrid e hK μ Y r t) ≤ _ at c
  rw [bits_pow ep,bits_mul (Real.rpow_pos_of_pos live _) er,bits_pow live] at c
  linarith only [c,b,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ((one_le_div hq).mpr le))]

theorem order_pos (hc : 0 < c) : 0 < order c := div_pos hc (by positivity)

theorem order_mono (hc : 0 ≤ c) (le : c ≤ u) : order c ≤ order u := by
  have pu := hc.trans le
  rw [order,order,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [le]

theorem order_slope (hc : 0 < c) (hu : 0 < u) (k s : ℝ) :
    (order u / order c)*(1-order c)*(k-c*((k-s)/u)) =
      (order u / order c-1)*k+(1-order u)*s := by
  unfold order
  field_simp
  ring

theorem order_ratio (hc : 0 < c) : order c / (1-order c) = c := by
  have p := sub_pos.mpr (order_lt hc.le)
  rw [div_eq_iff p.ne',order]
  field_simp
  ring

end CutOverlaps.Lorentz.Spectrum
end

/-! Ball and cylinder costs at real resolution. The zero-mass case
is kept separate since the logarithm is total at zero. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open MeasureTheory

theorem unit_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x ≤ y ↔ bits y ≤ bits x := by
  rw [bits,bits,div_le_div_iff_of_pos_right log_two_pos,neg_le_neg_iff,
    Real.log_le_log_iff hx hy]

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr log_two_pos))
  exact h.congr fun t => by simp [mesh,Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num)]

def steps (a t : ℝ) : ℕ := ⌈t/a⌉₊

theorem enough_steps {a : ℝ} (ha : 0 < a) (t : ℝ) : t ≤ steps a t * a :=
  (div_le_iff₀ ha).mp (Nat.le_ceil _)

theorem steps_large {a : ℝ} (ha : 0 < a) : Tendsto (steps a) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_id (α := ℝ)).atTop_div_const ha)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {D r R : ℝ}

theorem ball_small (exactDim : Ball.Exact μ D) (lt : r < D) (pR : 0 < R) :
    ∀ᵐ y ∂μ, ∀ᶠ t : ℝ in atTop, μ.real (ball y (R*mesh t)) ≤ mesh (r*t) := by
  obtain ⟨s,rs,sd⟩ := exists_between lt
  have h := mesh_limit.const_mul R
  rw [mul_zero] at h
  have lim : Tendsto (fun t => R*mesh t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun t => mul_pos pR (mesh_pos t)⟩
  filter_upwards [exactDim] with y hy
  filter_upwards [(hy.comp lim).eventually_const_lt sd,h.eventually_lt_const one_pos,
    eventually_ge_atTop (-s*bits R/(s-r))] with t good small large
  have p := mul_pos pR (mesh_pos t)
  let m := μ.real (ball y (R*mesh t))
  rcases (measureReal_nonneg : 0 ≤ m).eq_or_lt with zero | live
  · exact zero.symm.trans_le (mesh_pos _).le
  have v : s*(bits R + t) ≤ bits m := by
    rw [←mesh_bits t,←bits_mul pR (mesh_pos t),bits,bits,←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [(lt_div_iff_of_neg (Real.log_neg p small)).mp good]) log_two_pos.le
  rw [unit_cost live (mesh_pos _),mesh_bits]
  exact le_trans (by linarith only [(div_le_iff₀ (sub_pos.mpr rs)).mp large]) v

end CutOverlaps.Lorentz.Spectrum
end

/-! Low powers transfer across a finite relation. Each target cell
can serve at most M source labels. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

variable {Z I : Type*} {q a u : ℝ}

theorem low_count (s : Finset Z) (v : Finset I) (R : Z → I → Prop)
    (M : ℕ) (bound : ∀ i, (s.filter (fun z => R z i)).card ≤ M)
    (α : Z → ℝ) (p : I → ℝ) (nn : ∀ z, 0 ≤ α z) (pp : ∀ i, 0 ≤ p i)
    (hq : 0 < q) (sq : q < 1) (pu : 0 < u) (ha : 0 < a)
    (live : 1/2 ≤ ∑ z ∈ s, α z) (small : ∀ z, α z ≤ u)
    (transfer : ∀ z, a*α z ≤ ∑ i ∈ v.filter (R z), p i) :
    a^q * (1/2) ≤ u^(1-q) * (M * ∑ i ∈ v, (p i)^q) := by
  have pq := (Real.rpow_pos_of_pos ha q).le
  have pu' := (Real.rpow_pos_of_pos pu (1-q)).le
  have le := overlap_sum s v R M bound (fun i => (p i)^q)
    (fun i => Real.rpow_nonneg (pp i) _)
  apply (mul_le_mul_of_nonneg_left live pq).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left le pu')
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have vq := (Real.rpow_le_rpow (mul_nonneg ha.le (nn z)) (transfer z) hq.le).trans
    (powers _ _ pp hq sq.le)
  have vu := Real.rpow_le_rpow (nn z) (small z) (sub_nonneg.mpr sq.le)
  refine le_trans ?_ (mul_le_mul vu vq (Real.rpow_nonneg (mul_nonneg ha.le (nn z)) _) pu')
  rcases (nn z).eq_or_lt with h|h
  · simp [←h,Real.zero_rpow hq.ne']
  apply le_of_eq
  rw [Real.mul_rpow ha.le h.le,mul_left_comm,←Real.rpow_add h,sub_add_cancel,Real.rpow_one]

end CutOverlaps.Lorentz.Spectrum
end

/-! Transfer a good part of a trial through disjoint spelling
cylinders. No independence of the reference is assumed. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ} {K : Set E} {t C : ℝ}

open MeasureTheory
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
variable [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]

theorem transfer_event (U : X → I) (V : Y → J) (mv : Measurable V)
    (φ : I → J) (inj : Function.Injective φ)
    (G : Set X) (H : Set Y) (a : ℝ) (ha : 0 ≤ a)
    (mass : ∀ x ∈ G, a*μ.real {x' | U x' = U x} ≤ ρ.real {y | V y = φ (U x)})
    (hit : ∀ x ∈ G, ∀ y, V y = φ (U x) → y ∈ H) :
    a * μ.real G ≤ ρ.real H := by
  let S := Finset.univ.filter fun i => ∃ x ∈ G, U x = i
  let A := fun i => {x | U x = i}
  let B := fun i => {y | V y = φ i}
  have sub : G ⊆ ⋃ i ∈ S, A i := fun x hx =>
    mem_iUnion₂.mpr ⟨U x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩,rfl⟩
  have good (i) (hi : i ∈ S) : a*μ.real (A i) ≤ ρ.real (B i) := by
    obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hi).2
    exact mass x hx
  have far : (↑S : Set I).PairwiseDisjoint B := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne (inj ((show _ = φ i from hi).symm.trans hj))
  have known (i) (_hi : i ∈ S) : MeasurableSet (B i) :=
    mv (measurableSet_singleton (φ i))
  have contained : (⋃ i ∈ S, B i) ⊆ H := by
    intro y hy
    obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp hy
    obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hi).2
    exact hit x hx y m
  have l := (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le S A)
  refine (mul_le_mul_of_nonneg_left l ha).trans ?_
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum good).trans
  rw [←measureReal_biUnion_finset far known (fun _ _ => measure_ne_top _ _)]
  exact measureReal_mono contained (measure_ne_top _ _)

theorem event_limit (G : ℝ → Set X) (known : ∀ t, MeasurableSet (G t))
    (good : ∀ᵐ x ∂μ, ∀ᶠ t in atTop, x ∈ G t) :
    Tendsto (fun t => μ.real (G t)) atTop (𝓝 1) := by
  let F := fun t => (G t).indicator (1 : X → ℝ)
  have meas (t) : Integrable (F t) μ := (integrable_const (1:ℝ)).indicator (known t)
  have bound (t) : ∀ᵐ x ∂μ, ‖F t x‖ ≤ (1:ℝ) := by
    refine ae_of_all _ fun x => ?_
    by_cases h : x ∈ G t <;> simp [F,h]
  have lim : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) atTop (𝓝 1) := by
    filter_upwards [good] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with t ht
    simp [F,ht]
  have h := tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => 1)
    (fun _ => (1:ℝ)) (Eventually.of_forall fun t => (meas t).aestronglyMeasurable)
    (Eventually.of_forall bound) (integrable_const _) lim
  rw [integral_const,probReal_univ,one_smul] at h
  exact h.congr fun t => integral_indicator_one (known t)

end CutOverlaps.Lorentz.Spectrum
end

/-! Choose a strict upper comparison even when the supporting slope
of the capped formula is attained only at infinity. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A)

variable [Nonempty A] {k c T : ℝ}

theorem strict_price (hc : 0 < c) (ht : M.B k c < T) :
    ∃ u : ℝ, c ≤ u ∧ ∃ s : ℝ, M.S u < s ∧ k-c*((k-s)/u) < T := by
  let S := (fun u => (k-M.S u) / u) '' Ici c
  have high : (k-M.B k c)/c ∈ upperBounds S := by
    rintro _ ⟨u,h,rfl⟩
    exact M.dual_bound k hc h
  have h : (k-T)/c < sSup S := by
    rw [div_lt_iff₀ hc]
    rw [M.dual k hc] at ht
    linarith only [ht]
  obtain ⟨_,⟨u,hu,rfl⟩,g⟩ :=
    (lt_csSup_iff ⟨_,high⟩ ((nonempty_Ici (a := c)).image _)).mp h
  have pu := hc.trans_le (show c ≤ u from hu)
  have v : M.S u < k-((k-T)/c)*u := by linarith only [(lt_div_iff₀ pu).mp g]
  obtain ⟨s,hs,ls⟩ := exists_between v
  have a : (k-T)/c < (k-s)/u := (lt_div_iff₀ pu).mpr (by linarith only [ls])
  exact ⟨u,hu,s,hs,by linarith only [(div_lt_iff₀ hc).mp a]⟩

end Model
end CutOverlaps.Lorentz.Spectrum
end
