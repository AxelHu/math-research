import TriadicLaw

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Cells Dyadic Line

namespace Isolation
namespace Direct

/-! ## Comparing two histograms without a lower mass cutoff

For any one translation of the labels, the chance of losing more
than b bits is at most 2^(-b). The reference histogram may be different
from the one generating the sample.
-/

namespace Triadic

section Rare
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem rare (f g : Ω → ℤ) (hf : (range f).Finite) (mg : Measurable g)
    (a : ℤ) {δ : ℝ} (hd : 0 ≤ δ) :
    μ.real {x | weight μ f (f x) < δ * weight μ g (f x + a)} ≤ δ := by
  let F := hf.toFinset.filter fun t => weight μ f t < δ * weight μ g (t+a)
  have cover : {x | weight μ f (f x) < δ * weight μ g (f x + a)} ⊆
      ⋃ t ∈ F, {x | f x = t} := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨f x,Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr (mem_range_self _),hx⟩,
      rfl⟩
  have total : (∑ t ∈ F, weight μ g (t+a)) ≤ 1 := by
    have disj : (↑F : Set ℤ).PairwiseDisjoint (fun t => {x | g x = t+a}) := by
      intro i _ j _ ne
      exact disjoint_left.mpr fun x h₁ h₂ => ne (add_right_cancel
        ((show g x = i+a from h₁).symm.trans h₂))
    unfold weight
    rw [← measureReal_biUnion_finset disj (fun t _ => mg (measurableSet_singleton (t+a)))]
    exact measureReal_le_one
  refine (measureReal_mono cover (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ t ∈ F, δ * weight μ g (t+a) :=
      Finset.sum_le_sum fun _ ht => (Finset.mem_filter.mp ht).2.le
    _ ≤ δ := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hd total

theorem rare_list (f g : Ω → ℤ) (hf : (range f).Finite) (mg : Measurable g)
    (L : Finset ℤ) {δ : ℝ} (hd : 0 ≤ δ) :
    μ.real {x | ∃ a ∈ L, weight μ f (f x) < δ * weight μ g (f x + a)} ≤ L.card * δ := by
  have e : {x | ∃ a ∈ L, weight μ f (f x) < δ * weight μ g (f x + a)} =
      ⋃ a ∈ L, {x | weight μ f (f x) < δ * weight μ g (f x + a)} := by ext; simp
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul L
    (fun a => μ.real {x | weight μ f (f x) < δ * weight μ g (f x + a)}) δ
    (fun a _ => rare μ f g hf mg a hd)

theorem summable_exception {E : ℕ → Set Ω} {C r : ℝ} (hr : 0 ≤ r) (lt : r < 1)
    (h : ∀ n, μ.real (E n) ≤ C * r^n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  have sm : Summable (fun n => μ.real (E n)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) h
      ((summable_geometric_of_lt_one hr lt).mul_left C)
  apply ae_eventually_notMem
  have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sm
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
  rw [←eq]
  exact ENNReal.ofReal_ne_top

theorem live (f : ℕ → Ω → ℤ) : ∀ᵐ x ∂μ, ∀ n, 0 < weight μ (f n) (f n x) := by
  refine ae_all_iff.mpr fun n => ?_
  have rows : ∀ᵐ x ∂μ, ∀ i : ℤ, f n x = i → 0 < weight μ (f n) i := by
    apply ae_all_iff.mpr
    intro i
    by_cases pos : 0 < weight μ (f n) i
    · exact ae_of_all _ fun _ _ => pos
    have z : μ {x | f n x = i} = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
      exact le_antisymm (not_lt.mp pos) measureReal_nonneg
    filter_upwards [ae_iff.mpr (show μ {x | ¬ f n x ≠ i} = 0 by simpa using z)] with x hx
    exact fun e => (hx e).elim
  exact rows.mono fun x hx => hx _ rfl

end Rare
/-! ## Lifts and adjacent cells -/

def lineIndex (p q : ℤ) (n : ℕ) (x : Path Digit) := cell n (value p q x)

def circleIndex (p q : ℤ) (n : ℕ) (x : Path Digit) := arc n (value p q x)

theorem line_finite (p q : ℤ) (n : ℕ) : (range (lineIndex p q n)).Finite := by
  let F := (box p q) ×ˢ Finset.Ico (0:ℤ) (3^n)
  let lift (a : ℤ × ℤ) := a.2 + a.1 * 3^n
  apply ((F.image lift).finite_toSet).subset
  rintro _ ⟨x,rfl⟩
  refine Finset.mem_image.mpr ⟨(⌊value p q x⌋,arc n (value p q x)),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨floor_mem _ _ _,Finset.mem_Ico.mpr (arc_bounds _ _)⟩
  dsimp only [lift,lineIndex]
  rw [arc_lift,sub_add_cancel]

def lineMass (p q : ℤ) (n : ℕ) (x : Path Digit) :=
  weight source.law (lineIndex p q n) (lineIndex p q n x)

def arcMass (p q : ℤ) (n : ℕ) (x : Path Digit) :=
  weight source.law (circleIndex p q n) (circleIndex p q n x)

theorem projects (p q : ℤ) (n : ℕ) (x : Path Digit) :
    lineMass p q n x ≤ arcMass p q n x := by
  refine measureReal_mono ?_
  intro y hy
  change cell n (value p q y) = cell n (value p q x) at hy
  change arc n (value p q y) = arc n (value p q x)
  rw [arc_mod,arc_mod,hy]

theorem lift_loss (p q : ℤ) (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    source.law.real {x | lineMass p q n x < δ * arcMass p q n x} ≤ (margin p q:ℝ) * δ := by
  let L := (box p q).image (fun b => -(b*3^n))
  have bound : L.card ≤ margin p q := Finset.card_image_le.trans_eq (box_card _ _)
  have m : Measurable (circleIndex p q n) :=
    (cell_measurable n).comp (value_measurable p q).fract
  refine le_trans (measureReal_mono ?_) (le_trans
    (rare_list source.law _ _ (line_finite p q n) m L hd)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) hd))
  intro x hx
  refine ⟨_,Finset.mem_image.mpr ⟨_,floor_mem p q x,rfl⟩,?_⟩
  rw [← sub_eq_add_neg,show lineIndex p q n x - ⌊value p q x⌋*3^n =
    circleIndex p q n x from (arc_lift _ _).symm]
  exact hx

def neighborMass (p q : ℤ) (n : ℕ) (x : Path Digit) (a : ℤ) :=
  weight source.law (lineIndex p q n) (lineIndex p q n x + a)

def sides : Finset ℤ := {-1,1}

theorem neighbor_loss (p q : ℤ) (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    source.law.real {x | ∃ a ∈ sides, lineMass p q n x < δ * neighborMass p q n x a} ≤ 2 * δ := by
  have m : Measurable (lineIndex p q n) := (cell_measurable n).comp (value_measurable p q)
  have l := rare_list source.law _ _ (line_finite p q n) m sides hd
  rw [show sides.card = 2 by decide,Nat.cast_ofNat] at l
  exact l

/-! ## Almost-sure transfer and the two neighboring cells -/

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : ℕ → Ω → ℝ} {C : ℝ}

theorem penalty {a b ε : ℝ} (pa : 0 < a) (ab : a ≤ b) (n : ℕ)
    (price : Real.exp (-(ε*Real.log 2))^n * b ≤ a) :
    bits a - bits b ≤ n * ε := by
  have pb := pa.trans_le ab
  rw [← Real.exp_nat_mul] at price
  have l := Real.log_le_log (mul_pos (Real.exp_pos _) pb) price
  rw [Real.log_mul (Real.exp_pos _).ne' pb.ne',Real.log_exp] at l
  rw [bits,bits,← sub_div,div_le_iff₀ log_two_pos]
  linarith only [l]

/-- An O(δ) bound on the mass of cells losing a factor 1/δ
makes their information difference sublinear almost surely. -/
theorem comparison
    (ordered : ∀ᵐ x ∂μ, ∀ n, 0 < f n x ∧ f n x ≤ g n x)
    (exception : ∀ n (δ : ℝ), 0 ≤ δ → μ.real {x | f n x < δ * g n x} ≤ C * δ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (bits (f n x) - bits (g n x)) / n) atTop (𝓝 0) := by
  apply Information.almost_limit
  · intro t ht
    filter_upwards [ordered] with x hx
    exact Eventually.of_forall fun n => (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      ht.le).trans (sub_nonneg.mpr (Cells.bit_order (hx n).1 (hx n).2))
  intro ε he
  let r := Real.exp (-(ε*Real.log 2))
  have p : 0 < r := Real.exp_pos _
  have lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos he log_two_pos))
  have b := summable_exception μ (E := fun n => {x | f n x < r^n * g n x}) p.le lt
    (fun n => exception n _ (pow_nonneg p.le n))
  filter_upwards [ordered,b] with x hx hb
  filter_upwards [hb] with n hn
  exact penalty (hx n).1 (hx n).2 n (le_of_not_gt hn)

end Transfer

def scale (n : ℕ) : ℝ := 1 / 3^n

def ballMass (p q : ℤ) (n : ℕ) (x : Path Digit) :=
  (Scalar.imageLaw p q).real (Metric.ball (value p q x) (scale n))

theorem inside (n : ℕ) {u v : ℝ} (same : cell n u = cell n v) :
    u ∈ Metric.ball v (scale n) := by
  have a := Int.floor_le ((3:ℝ)^n*u)
  have b := Int.lt_floor_add_one ((3:ℝ)^n*u)
  have c := Int.floor_le ((3:ℝ)^n*v)
  have d := Int.lt_floor_add_one ((3:ℝ)^n*v)
  unfold cell at same
  rw [same] at a b
  rw [Metric.mem_ball,Real.dist_eq,scale,lt_div_iff₀ (by positivity),mul_comm,
    ← abs_of_pos (show 0 < (3:ℝ)^n by positivity),← abs_mul,mul_sub,abs_lt]
  constructor <;> linarith

theorem three (n : ℕ) {u v : ℝ} (near : u ∈ Metric.ball v (scale n)) :
    cell n u = cell n v ∨ cell n u = cell n v + (-1) ∨ cell n u = cell n v + 1 := by
  rw [Metric.mem_ball,Real.dist_eq,scale,lt_div_iff₀ (by positivity),mul_comm,
    ← abs_of_pos (show 0 < (3:ℝ)^n by positivity),← abs_mul,mul_sub,abs_lt] at near
  have a : cell n u < cell n v + 2 := by
    rw [cell,Int.floor_lt]
    push_cast
    unfold cell
    linarith only [near.2,Int.lt_floor_add_one ((3:ℝ)^n*v)]
  have b : cell n v < cell n u + 2 := by
    rw [cell,Int.floor_lt]
    push_cast
    unfold cell
    linarith only [near.1,Int.lt_floor_add_one ((3:ℝ)^n*u)]
  omega

theorem three_masses (p q : ℤ) (n : ℕ) (x : Path Digit) :
    lineMass p q n x ≤ ballMass p q n x ∧
    ballMass p q n x ≤ lineMass p q n x + (neighborMass p q n x (-1) + neighborMass p q n x 1) := by
  have e : ballMass p q n x =
      source.law.real (value p q ⁻¹' Metric.ball (value p q x) (scale n)) :=
    congrArg ENNReal.toReal (Measure.map_apply (value_measurable p q) measurableSet_ball)
  let U (t : ℤ) := {y | lineIndex p q n y = t}
  let a := lineIndex p q n x
  have cover : value p q ⁻¹' Metric.ball (value p q x) (scale n) ⊆
      U a ∪ (U (a+(-1)) ∪ U (a+1)) := fun _ h => three n h
  rw [e]
  refine ⟨measureReal_mono (fun _ h => inside n h), (measureReal_mono cover).trans ?_⟩
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))

theorem ball_loss (p q : ℤ) (n : ℕ) (δ : ℝ) (hd : 0 ≤ δ) :
    source.law.real {x | lineMass p q n x < δ * ballMass p q n x} ≤ 6*δ := by
  by_cases u : 3*δ ≤ 1
  · have b := neighbor_loss p q n (δ:=3*δ) (by positivity)
    rw [show (6:ℝ)*δ = 2*(3*δ) by ring]
    refine le_trans (measureReal_mono ?_) b
    intro x hx
    change lineMass p q n x < δ * ballMass p q n x at hx
    by_contra bad
    have le (a : ℤ) (ha : a ∈ sides) : 3*δ*neighborMass p q n x a ≤ lineMass p q n x :=
      le_of_not_gt fun h => bad ⟨a,ha,h⟩
    have c := mul_le_mul_of_nonneg_left (three_masses p q n x).2 hd
    have d := mul_le_of_le_one_left
      (show 0 ≤ lineMass p q n x from measureReal_nonneg) u
    linarith only [hx,le (-1) (by decide),le 1 (by decide),c,d]
  exact measureReal_le_one.trans (by linarith)

/-! ## Recovering the dimension through the circle, line cells and balls -/

theorem line_limit (p q : ℤ) :
    ∀ᵐ x ∂source.law, Tendsto (fun n : ℕ => bits (lineMass p q n x) / n)
      atTop (𝓝 (circleRate p q)) := by
  have h : ∀ᵐ x ∂source.law, ∀ n, 0 < lineMass p q n x ∧ lineMass p q n x ≤ arcMass p q n x :=
    (live source.law (lineIndex p q)).mono fun x hx n => ⟨hx n,projects p q n x⟩
  have transfer := comparison h (fun n _ hd => lift_loss p q n hd)
  have mp : MeasurePreserving (circle p q) source.law (ν p q) :=
    ⟨(value_measurable p q).fract,rfl⟩
  filter_upwards [transfer,mp.quasiMeasurePreserving.ae (circle_typical p q)] with x hx hν
  have rate : Tendsto (fun n : ℕ => bits (arcMass p q n x) / n) atTop (𝓝 (circleRate p q)) := by
    refine hν.congr fun n => ?_
    rw [ν,content_pull _ mp.measurable]
    rfl
  have result := hx.add rate
  simpa only [sub_div,sub_add_cancel,zero_add] using result

theorem line_typical (p q : ℤ) :
    ∀ᵐ z ∂Scalar.imageLaw p q, Tendsto (fun n : ℕ => content (Scalar.imageLaw p q) n z / n)
      atTop (𝓝 (circleRate p q)) := by
  apply (ae_map_iff (value_measurable p q).aemeasurable (measurableSet_tendsto _ (fun n =>
    (content_measurable (Scalar.imageLaw p q) n).div_const n))).mpr
  filter_upwards [line_limit p q] with x hx
  refine hx.congr fun n => ?_
  change _ = content (source.law.map (value p q)) n (value p q x) / n
  rw [content_pull _ (value_measurable p q)]
  rfl

theorem triadic_limit (p q : ℤ) :
    ∀ᵐ x ∂source.law, Tendsto (fun n : ℕ => bits (ballMass p q n x) / n)
      atTop (𝓝 (circleRate p q)) := by
  have h : ∀ᵐ x ∂source.law, ∀ n, 0 < lineMass p q n x ∧ lineMass p q n x ≤ ballMass p q n x :=
    (live source.law (lineIndex p q)).mono fun x hx n => ⟨hx n,(three_masses p q n x).1⟩
  filter_upwards [line_limit p q, comparison h (ball_loss p q)] with x hx ht
  have result := hx.sub ht
  simpa only [sub_div,sub_sub_cancel,sub_zero] using result

theorem triadic_between (n : ℕ) :
    scale (depth 0 exponent n + 1) ≤ period n ∧ period n ≤ scale (depth 0 exponent n) := by
  have le := depth_bounds le_rfl exponent_pos n
  have sc (m : ℕ) : bits (scale m) = m*exponent := by
    rw [bits,scale,one_div,Real.log_inv,neg_neg,Real.log_pow,exponent]
    ring
  have pos (m : ℕ) : 0 < scale m := by unfold scale; positivity
  refine ⟨radius_order (pos _) (period_pos _) ?_,radius_order (period_pos _) (pos _) ?_⟩
  · rw [bits_period,sc,Nat.cast_add,Nat.cast_one]
    linarith only [le.2]
  rw [bits_period,sc]
  linarith only [le.1]

theorem dyadic_grid (p q : ℤ) :
    ∀ᵐ x ∂source.law, Ball.Dyadic (Scalar.imageLaw p q) (limitD p q) (value p q x) := by
  filter_upwards [triadic_limit p q,live source.law (lineIndex p q)] with x hx good
  let μ := Scalar.imageLaw (p:ℝ) q
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (value_measurable p q).aemeasurable
  have pos (i : ℕ) : 0 < ballMass p q i x := (good i).trans_le (three_masses p q i x).1
  have le (n : ℕ) : ballMass p q (depth 0 exponent n + 1) x ≤
      μ.real (Metric.ball (value p q x) (period n)) :=
    measureReal_mono (Metric.ball_subset_ball (triadic_between n).1)
  have live' (n : ℕ) := (pos _).trans_le (le n)
  refine ⟨live',?_⟩
  have lim (b : ℕ) := change_scale (a:=0) le_rfl exponent_pos
    (f := fun m => bits (ballMass p q m x)) hx b
  rw [← rate_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim 0) (lim 1)
  · refine Eventually.of_forall fun n => div_le_div_of_nonneg_right
      (Cells.bit_order (live' n) ?_) (by positivity)
    exact measureReal_mono (μ:=μ) (Metric.ball_subset_ball (triadic_between n).2)
  exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (Cells.bit_order (pos _) (le n))
    (by positivity)

/-- The paper's grid argument, with no use of the disjoint-block
sandwich or of the stationary similarity dimension theorem. -/
theorem dimension_from_grid (p q : ℤ) :
    Ball.Hausdorff (Scalar.imageLaw p q) (limitD p q) := by
  haveI : IsProbabilityMeasure (Scalar.imageLaw p q) :=
    Measure.isProbabilityMeasure_map (value_measurable p q).aemeasurable
  apply Ball.hausdorff _ (limitD_nn p q)
  exact (ae_map_iff (value_measurable p q).aemeasurable
    (Ball.measurable_dyadic (Scalar.imageLaw p q) (limitD p q))).mpr (dyadic_grid p q)

theorem grid_input (p q : ℤ) :
    Ergodic turn (ν p q) ∧
    (∀ n, |(∫ z, content (ν p q) n z ∂ν p q) - residueCost p q n| ≤ allowance p q) ∧
    circleRate p q / exponent = Scalar.dimension p q ∧
    Ball.Hausdorff (Scalar.imageLaw p q) (Scalar.dimension p q) ∧
    Scalar.dimension p q ≤ 1 ∧
    Tendsto (fun n : ℕ => blockCost p q n / (n * exponent)) atTop (𝓝 (Scalar.dimension p q)) ∧
    Tendsto (fun n : ℕ => residueCost p q n / (n * exponent)) atTop (𝓝 (Scalar.dimension p q)) := by
  have haus := dimension_from_grid p q
  have scalar : Scalar.dimension p q = limitD p q := by
    rw [Scalar.dimension,haus.lower,ENNReal.toReal_ofReal (limitD_nn p q)]
  rw [scalar]
  exact ⟨circle_ergodic p q,grid_budget p q,rate_eq p q,haus,limitD_le_one p q,rate p q,
    residue_rate p q⟩

end Triadic

end Direct
end Isolation
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
