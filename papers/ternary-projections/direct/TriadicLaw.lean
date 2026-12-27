import TriadicBase
import PartitionNames

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Transfer Components Phase Past Past.Dynamic
open Cells Dyadic Line

namespace Isolation
namespace Direct

/-! ## The circle factor and its half-open grids -/

namespace Triadic

def cell (n : ℕ) (z : ℝ) := ⌊(3:ℝ)^n * z⌋

def arc (n : ℕ) (z : ℝ) := cell n (Int.fract z)

def turn (z : ℝ) := Int.fract (3*z)

def circle (p q : ℤ) (x : Path Digit) := Int.fract (value p q x)

def ν (p q : ℤ) := source.law.map (circle p q)

theorem arc_bounds (n : ℕ) (z : ℝ) : 0 ≤ arc n z ∧ arc n z < 3^n := by
  rw [arc,cell,Int.le_floor,Int.floor_lt]
  push_cast
  exact ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
    mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)⟩

theorem arc_lift (n : ℕ) (z : ℝ) : arc n z = cell n z - ⌊z⌋*3^n := by
  have e : (3:ℝ)^n * Int.fract z = (3:ℝ)^n * z - ((⌊z⌋ * 3^n:ℤ):ℝ) := by
    rw [Int.fract,mul_sub]
    push_cast
    ring
  rw [arc,cell,e,Int.floor_sub_intCast]
  rfl

theorem arc_mod (n : ℕ) (z : ℝ) : arc n z = cell n z % (3:ℤ)^n := by
  have b := arc_bounds n z
  calc
    _ = arc n z % (3:ℤ)^n := (Int.emod_eq_of_lt b.1 b.2).symm
    _ = _ := by rw [arc_lift,Int.sub_mul_emod_self_right]

theorem next_arc (n : ℕ) (z : ℝ) :
    arc (n+1) z = 3 * arc n z + arc 1 ((3:ℝ)^n * z) := by
  rw [arc_lift,arc_lift,arc_lift]
  unfold cell
  rw [pow_one,pow_succ' (3:ℝ),mul_assoc,pow_succ (3:ℤ)]
  ring

theorem shifted (p q : ℤ) (n : ℕ) (x : Path Digit) :
    Int.fract ((3:ℝ)^n * value p q x) = circle p q (shift n x) := by
  rw [split_value,Int.fract_intCast_add]
  rfl

theorem circle_ergodic (p q : ℤ) : Ergodic turn (ν p q) := by
  have mt : Measurable turn := (measurable_const.mul measurable_id).fract
  have mc : Measurable (circle p q) := (value_measurable p q).fract
  have mp : MeasurePreserving (circle p q) source.law (ν p q) := ⟨mc,rfl⟩
  apply mp.ergodic_of_ergodic_semiconj (source.ergodic (b := 1) one_ne_zero) mt
  intro x
  have e : 3 * circle p q x =
      3^1 * value p q x + ((-(3*⌊value p q x⌋):ℤ):ℝ) := by
    rw [circle,Int.fract]
    push_cast
    ring
  rw [turn,e,Int.fract_add_intCast,shifted,Nat.cast_one]

theorem with_carry (p q : ℤ) (n : ℕ) (x : Path Digit) :
    arc n (value p q x) =
      (raw p q n x + ⌊value p q (shift n x)⌋) % (3:ℤ)^n := by
  rw [arc_mod,cell,split_value,Int.floor_intCast_add]

theorem cell_measurable (n : ℕ) : Measurable (cell n) :=
  (measurable_const.mul measurable_id).floor

def report (p q : ℤ) (n : ℕ) : Cells (Path Digit) :=
  byLabel (fun x => arc n (value p q x))
    (fun t => (((cell_measurable n).comp (value_measurable p q).fract)
      (measurableSet_singleton t)))
    ((Set.finite_Ico 0 ((3:ℤ)^n)).subset (by
      rintro _ ⟨x,rfl⟩
      exact arc_bounds _ _))

theorem refinement (p q : ℤ) : GridNames.Joins (report p q 1) (report p q) where
  start := by
    apply Cells.ext
    intro x
    ext y
    have zero (z : ℝ) : arc 0 z = 0 := by
      have b := arc_bounds 0 z
      rw [pow_zero] at b
      omega
    change arc 0 (value p q y) = arc 0 (value p q x) ↔ True
    simp only [zero]
  step n := by
    apply Cells.ext
    intro x
    ext y
    have next (w : Path Digit) : arc (n+1) (value p q w) =
        3 * arc n (value p q w) + arc 1 (value p q (shift n w)) := by
      rw [next_arc]
      congr 1
      exact congrArg (cell 1) (shifted p q n w)
    change arc (n+1) (value p q y) = arc (n+1) (value p q x) ↔
      arc n (value p q y) = arc n (value p q x) ∧
      arc 1 (value p q (shift n y)) = arc 1 (value p q (shift n x))
    rw [next,next]
    have b (z : ℝ) : 0 ≤ arc 1 z ∧ arc 1 z < 3 := by simpa using arc_bounds 1 z
    have a := b (value p q (shift n y))
    have c := b (value p q (shift n x))
    omega

/-! ## The terminal carry between the circle grid and the residue -/

def box (p q : ℤ) := Finset.Icc (-(widthCost p q:ℤ)) (widthCost p q:ℤ)

theorem box_card (p q : ℤ) : (box p q).card = margin p q := by
  rw [box,Int.card_Icc,margin]
  omega

theorem floor_mem (p q : ℤ) (x : Path Digit) : ⌊value p q x⌋ ∈ box p q := by
  have le := abs_le.mp (bounded p q x)
  rw [box,Finset.mem_Icc,Int.le_floor]
  constructor
  · push_cast
    exact le.1
  apply (Int.cast_le (R:=ℝ)).mp
  push_cast
  exact (Int.floor_le _).trans le.2

def rest (p q : ℤ) (n : ℕ) (x : Path Digit) := raw p q n x % (3:ℤ)^n

def residueReport (p q : ℤ) (n : ℕ) : Cells (Path Digit) :=
  observation (fun w => residue p q n (reversed n w))

theorem same_residue (p q : ℤ) (n : ℕ) (x y : Path Digit) :
    y ∈ (residueReport p q n).atPoint x ↔ rest p q n y = rest p q n x := by
  change residue p q n (reversed n (block 0 n y)) = residue p q n (reversed n (block 0 n x)) ↔ _
  rw [residue,residue,label_value,label_value]
  rfl

theorem residue_entropy (p q : ℤ) (n : ℕ) :
    entropyOf source (residueReport p q n) = residueCost p q n := by
  rw [residueReport,reading_info]
  exact transport (reversed n) _ (residue p q n) (by intros; rfl)

theorem from_residue (p q : ℤ) (n : ℕ) :
    Lists (report p q n) (residueReport p q n) (margin p q) := by
  intro x
  let t (c : ℤ) := {y | arc n (value p q y) = (rest p q n x + c) % 3^n}
  refine ⟨(box p q).image t, Finset.card_image_le.trans_eq (box_card _ _),?_⟩
  intro y hy
  have eq := (same_residue _ _ _ _ _).mp hy
  refine Finset.mem_image.mpr ⟨_,floor_mem p q (shift n y),?_⟩
  ext z
  change arc n (value p q z) = (rest p q n x + ⌊value p q (shift n y)⌋) % 3^n ↔
    arc n (value p q z) = arc n (value p q y)
  rw [← eq,rest,Int.emod_add_emod,with_carry p q n y]

theorem to_residue (p q : ℤ) (n : ℕ) :
    Lists (residueReport p q n) (report p q n) (margin p q) := by
  intro x
  let t (c : ℤ) := {y | rest p q n y = (arc n (value p q x) - c) % 3^n}
  refine ⟨(box p q).image t, Finset.card_image_le.trans_eq (box_card _ _),?_⟩
  intro y hy
  change arc n (value p q y) = arc n (value p q x) at hy
  refine Finset.mem_image.mpr ⟨_,floor_mem p q (shift n y),?_⟩
  ext z
  rw [same_residue]
  dsimp only [t,mem_setOf_eq]
  rw [← hy,with_carry,Int.emod_sub_emod,add_sub_cancel_right]
  rfl

theorem bounded_lists {X Y : Cells (Path Digit)} {N : ℕ} (h : Lists X Y N) (hp : 0 < N) :
    entropyOf source X ≤ entropyOf source Y + logSize N := by
  have b := h.price source.law hp MeasurableSet.univ
  rw [probReal_univ,one_mul,bits,one_div,Real.log_inv,neg_neg] at b
  exact (le_add_of_nonneg_right (entropy_nonneg source.law MeasurableSet.univ Y X)).trans
    ((swap_cost source X Y).le.trans (add_le_add le_rfl b))

theorem carry_budget (p q : ℤ) (n : ℕ) :
    |entropyOf source (report p q n) - residueCost p q n| ≤ allowance p q := by
  rw [← residue_entropy,abs_le]
  have a := bounded_lists (from_residue p q n) (margin_pos _ _)
  have b := bounded_lists (to_residue p q n) (margin_pos _ _)
  change _ ∧ _ ≤ logSize (margin p q)
  constructor
  · change -logSize (margin p q) ≤ _
    linarith only [b]
  linarith only [a]

def circleRate (p q : ℤ) := GridNames.speed source.law (report p q 1) (report p q)

theorem rate_eq (p q : ℤ) : circleRate p q / exponent = limitD p q := by
  have lim := (GridNames.mean source.law (source.ergodic (b:=1) one_ne_zero)
    (refinement p q)).div_const exponent
  simp only [← div_mul_eq_div_div] at lim
  change Tendsto (fun n : ℕ => entropyOf source (report p q n) / (n*exponent)) atTop
    (𝓝 (circleRate p q / exponent)) at lim
  have tiny : Tendsto (fun n : ℕ => allowance p q / (n*exponent)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const exponent_pos)
  have b := residue_rate p q
  have up := b.add tiny
  have low := b.sub tiny
  rw [add_zero] at up
  rw [sub_zero] at low
  refine tendsto_nhds_unique lim (tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (carry_budget p q n)).1])
      (block_exponent_pos hn).le
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (carry_budget p q n)).2])
    (block_exponent_pos hn).le

def weight {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℤ) (t : ℤ) := μ.real {x | f x = t}

/-! ## The actual pushforward on the circle

These cells are half open, including at integer endpoints. The law of
the tail is unchanged even after specifying the complete first word.
-/

theorem terminal_copy (p q : ℤ) (n : ℕ) :
    source.law.map (fun x => (block 0 n x,value p q (shift n x))) =
      (source.law.map (block 0 n)).prod (Scalar.imageLaw p q) := by
  let tail := value p q ∘ shift (n:ℤ)
  have mt : Measurable tail := (value_measurable p q).comp (measurable_shift _)
  have eq : source.law.map tail = Scalar.imageLaw p q := by
    rw [← Measure.map_map (value_measurable _ _) (measurable_shift _),source.stationary]
    rfl
  have iid : (source.law.prod source.law).map (splice n) = source.law :=
    independent_splice coin _
  have e : (fun x => (block 0 n x,value p q (shift n x))) ∘ splice n =
      Prod.map (block 0 n) tail := by
    funext z
    have t (j : Bit) :
        Scalar.series (shift n (splice n z)) j = Scalar.series (shift n z.2) j := by
      apply tsum_congr
      intro i
      simp only [MobiusOverlaps.Cuts.shift,splice,if_neg (show ¬ (i:ℤ)+n < n by omega)]
    exact Prod.ext (before_splice n z.1 z.2) (by
      change value p q (shift n (splice n z)) = value p q (shift n z.2)
      rw [value,value,t,t])
  conv_lhs => rw [← iid]
  rw [← eq,Measure.map_map ((measurable_block 0 n).prodMk
    (show Measurable (fun x => value p q (shift n x)) from mt)) (measurable_splice _),e,
    Measure.map_prod_map _ _ (measurable_block 0 n) mt]

def region (n : ℕ) (z : ℝ) := {w | cell n w = cell n z}

theorem in_region (n : ℕ) (w z : ℝ) :
    w ∈ region n z ↔ (cell n z:ℝ) / 3^n ≤ w ∧ w < ((cell n z:ℝ)+1) / 3^n := by
  change ⌊(3:ℝ)^n*w⌋ = cell n z ↔ _
  rw [div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity),mul_comm w,Int.floor_eq_iff]

def content (μ : Measure ℝ) (n : ℕ) (z : ℝ) := bits (μ.real (region n z))

theorem content_measurable (μ : Measure ℝ) (n : ℕ) : Measurable (content μ n) :=
  (measurable_of_countable (fun i : ℤ => bits (μ.real {w | cell n w = i}))).comp
    (cell_measurable n)

theorem content_pull (μ : Measure (Path Digit)) {g : Path Digit → ℝ} (mg : Measurable g)
    (n : ℕ) (x : Path Digit) :
    content (μ.map g) n (g x) = bits (weight μ (cell n ∘ g) (cell n (g x))) := by
  rw [content,region,measureReal_def,Measure.map_apply mg (measurableSet_eq_fun (cell_measurable n)
    measurable_const)]
  rfl

theorem circle_entropy (p q : ℤ) (n : ℕ) :
    (∫ z, content (ν p q) n z ∂ν p q) = entropyOf source (report p q n) := by
  have mg : Measurable (circle p q) := (value_measurable p q).fract
  rw [ν,integral_map mg.aemeasurable (content_measurable _ _).aestronglyMeasurable,
    entropyOf,entropy,setIntegral_univ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [content_pull _ mg,one_score]
  rfl

theorem grid_budget (p q : ℤ) (n : ℕ) :
    |(∫ z, content (ν p q) n z ∂ν p q) - residueCost p q n| ≤ allowance p q := by
  rw [circle_entropy]
  exact carry_budget p q n

theorem circle_typical (p q : ℤ) :
    ∀ᵐ z ∂ν p q, Tendsto (fun n : ℕ => content (ν p q) n z / n) atTop
      (𝓝 (circleRate p q)) := by
  have mg : Measurable (circle p q) := (value_measurable p q).fract
  apply (ae_map_iff mg.aemeasurable (measurableSet_tendsto _ (fun n =>
    (content_measurable (ν p q) n).div_const n))).mpr
  filter_upwards [GridNames.almost_sure source.law (source.ergodic (b:=1) one_ne_zero)
    (refinement p q)] with x hx
  exact hx.congr fun n => by rw [ν,content_pull _ mg]; rfl

end Triadic

end Direct
end Isolation
end CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
end
