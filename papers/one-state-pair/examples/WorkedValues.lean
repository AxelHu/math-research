import Centre
import OneStatePair.Example
import OneStatePair.LengthCriterion

/-!
# The two numerical choices in Section 6 of paper 346

Use r = 1/3 throughout. All comparisons are exact integer power
comparisons, without floating-point logarithms.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

def thirdSlope := Real.log 2 / Real.log 3

theorem strict_third : 1 < 2 * thirdSlope ∧ 3 / 2 * thirdSlope < 1 := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have up := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
  have down := Real.log_lt_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 < 3^2)
  rw [Real.log_pow] at up
  rw [Real.log_pow,Real.log_pow] at down
  norm_num at up down
  rw [thirdSlope,← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [up,down]

def thirdInput := input (1/3) (by norm_num) (by norm_num)
abbrev thirdBase := thirdInput.system.bottom law

/-- The scores are ordered by value, including the runner-up. The
additional zero-family score tells which of the two candidates wins. -/
theorem switch :
    Ball.Hausdorff (thirdInput.system.measure law) thirdSlope ∧
    1 < 2 * thirdSlope ∧ 3/2 * thirdSlope < 1 ∧
    ∃ F : Bit → ℕ, Function.Injective F ∧
      (∀ i, ∀ᵐ x ∂noise, law.state (mark i x) = F i) ∧
      ∀ i j,
        (∀ m : ℕ, 0 < m → i + (m:Bit) = j →
          let q := Rows.single law (F i) (F j)
          q.price (F i) (F j) thirdBase thirdBase m = thirdSlope ∧
          q.first (F i) (F j) thirdBase m = thirdSlope ∧
          q.second (F i) (F j) thirdBase m = 1) ∧
        (score (F i) (F j) thirdBase thirdBase 2 2 = 2*thirdSlope ∧
          firstScore (F i) (F j) thirdBase 2 2 = 1 ∧
          secondScore (F i) (F j) thirdBase 2 2 = 2*thirdSlope) ∧
        (score (F i) (F j) thirdBase thirdBase 4 2 = 3/2*thirdSlope ∧
          firstScore (F i) (F j) thirdBase 4 2 = 3/2*thirdSlope ∧
          secondScore (F i) (F j) thirdBase 4 2 = 1) := by
  have hr : (0:ℝ) < 1/3 := by norm_num
  have lt : (1:ℝ)/3 < 1 := by norm_num
  have rat : ∃ a : ℚ, (a:ℝ) = 1/3 := ⟨1/3,by norm_num⟩
  have lo : thirdSlope < 1 := by linarith only [strict_third.2]
  have id : Real.log 2 / Real.log ((1:ℝ)/3)⁻¹ = thirdSlope := by
    rw [thirdSlope]; norm_num
  obtain ⟨F,inj,ph⟩ := phases law rfl
  refine ⟨?_,strict_third.1,strict_third.2,F,inj,ph,?_⟩
  · have dim := dimension hr lt rat
    rw [id,min_eq_right lo.le] at dim
    exact dim
  intro i j
  refine ⟨?_,?_,?_⟩
  · intro m hm ok
    have sorted := exact_row inj ph hr lt rat i j m hm ok
    dsimp only at sorted
    rw [id,min_eq_right lo.le,max_eq_left lo.le] at sorted
    have pos : 0 < Rows.mass law (F i) (F j) m := by
      rw [mass rfl inj ph,if_pos ok]
      norm_num
    refine ⟨?_,sorted⟩
    rw [Rows.one_price _ _ _ _ hm,sub_self,zero_add,Rows.read_eq _ pos]
    change (report (1/3) hr lt).free _ _ / _ * factor law (input (1/3) hr lt).system = _
    rw [bits inj ph hr lt rat i j m ok,div_self (by positivity),one_mul,factor,exponent,id]
  · have pair := exact_window inj ph hr lt rat i j 2
    dsimp only at pair
    rw [id,show ((↑(2:ℕ):ℝ)+2)/↑(2:ℕ)=2 by norm_num,
      min_eq_left strict_third.1.le,max_eq_right strict_third.1.le] at pair
    exact pair
  · have pair := exact_window inj ph hr lt rat i j 4
    dsimp only at pair
    rw [id,show ((↑(4:ℕ):ℝ)+2)/↑(4:ℕ)=3/2 by norm_num,
      min_eq_right strict_third.2.le,max_eq_left strict_third.2.le] at pair
    exact pair

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end

/-! ## Most of the words can be short (Section 7)

Give the two rows weights k-1 and 1. This is proportional to the
weights 1-1/k and 1/k in the paper and avoids a special case at k=0.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare

def sample (k m : ℕ) : Sample Bool where
  indices := Finset.univ
  size i := if i then m else 1
  weight i := if i then 1 else ((k-1:ℕ):ℝ)
  nonneg i _ := by split <;> positivity

theorem masses {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (sample k m).words = k ∧ (sample k m).total = m + (k:ℝ) - 1 := by
  let w : Bool → ℝ := fun i => if i then 1 else ((k-1:ℕ):ℝ)
  change (∑ i, w i) = k ∧ (∑ i, w i * (↑(if i then m else 1):ℝ)) = m + (k:ℝ) - 1
  simp only [w,Fintype.sum_bool,if_true,if_false,
    Bool.false_eq_true,Nat.cast_one,Nat.cast_sub (show 1 ≤ k by omega)]
  constructor <;> ring

theorem positive {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) : (sample k m).Positive := by
  constructor
  · rw [(masses hk m).2]
    have big : 2 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith only [big,Nat.cast_nonneg (α:=ℝ) m]
  intro j _ _
  change 0 < (if j then m else 1)
  cases j <;> simp [hm]

theorem means {k : ℕ} (hk : 2 ≤ k) :
    (sample k (k^2)).averageLength = k + 1 - 1/(k:ℝ) ∧
    (sample k k).averageLength = 2 - 1/(k:ℝ) := by
  have nz : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  delta Sample.averageLength
  simp only [(masses hk (k^2)).1,(masses hk (k^2)).2,
    (masses hk k).1,(masses hk k).2,Nat.cast_pow]
  constructor <;> field_simp
  ring

/-- Vanishing word frequency alone does not settle the universal recovery test. -/
theorem contrast :
    Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => (k:ℝ)^2 / (sample k (k^2)).total) atTop (𝓝 1) ∧
    Universal (fun k => sample k (k^2)) atTop ∧ ¬Universal (fun k => sample k k) atTop := by
  have large := eventually_ge_atTop (2:ℕ)
  have negligible : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have validA : ∀ᶠ k : ℕ in atTop, (sample k (k^2)).Positive :=
    large.mono fun _ big => positive big (pow_pos (by omega) _)
  have validB : ∀ᶠ k : ℕ in atTop, (sample k k).Positive :=
    large.mono fun _ big => positive big (by omega)
  refine ⟨negligible,?_,(criterion validA).mpr ?_,?_⟩
  · have lim := ((negligible.const_add 1).sub (negligible.pow 2)).inv₀
      (show (1:ℝ) + 0 - 0^2 ≠ 0 by norm_num)
    norm_num only [add_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,inv_one] at lim
    apply lim.congr'
    filter_upwards [large] with k hk
    have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [(masses hk (k^2)).2,Nat.cast_pow]
    change (1 + 1 / (k:ℝ) - (1 / k)^2)⁻¹ = _
    rw [inv_eq_iff_eq_inv,inv_div]
    field_simp
  · refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [large] with k hk
    have p : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rw [(means hk).1]
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) p]
  intro all
  obtain ⟨k,hk,h⟩ := (large.and (((criterion validB).mp all).eventually
    (eventually_ge_atTop (3:ℝ)))).exists
  rw [(means hk).2] at h
  linarith only [h,show (0:ℝ) ≤ 1/k by positivity]

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare
end

/-!
## Empty central blocks and equality in the finite estimate

Page 18 takes a window of width two without a central block.
The same law at width one attains both bounds in the window note.
-/

noncomputable section
open MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths
open Alternating

private theorem two_marks {F : Bit → ℕ} (inj : Function.Injective F)
    (ph : ∀ i, ∀ᵐ x ∂noise, law.state (mark i x) = F i) (i j : Bit) :
    visits law (F i) (F j) 0 2 = 1 ∧ letters law (F i) (F j) 0 2 = 2 := by
  have turn : i + (↑(1:ℕ):Bit) = j ↔ i ≠ j :=
    (by decide : ∀ a b : Bit, a + (↑(1:ℕ):Bit) = b ↔ a ≠ b) i j
  have twice : i + (↑(2:ℕ):Bit) = i :=
    (by decide : ∀ a : Bit, a + (↑(2:ℕ):Bit) = a) i
  have thrice : i + (↑(3:ℕ):Bit) = i + (↑(1:ℕ):Bit) :=
    (by decide : ∀ a : Bit, a + (↑(3:ℕ):Bit) = a + (↑(1:ℕ):Bit)) i
  delta visits letters pairs length
  simp only [Finset.sum_product,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceSub,Nat.reduceAdd,Alternating.mass rfl inj ph,twice,thrice,turn]
  by_cases same : i = j <;> norm_num [same]

theorem empty_centre {r : ℝ} (hr : 0 < r) (lt : r < 1) (rat : ∃ a : ℚ, (a:ℝ) = r) :
    ∃ F : Bit → ℕ, Function.Injective F ∧
      (∀ i, ∀ᵐ x ∂noise, law.state (mark i x) = F i) ∧
      ∀ i j, visits law (F i) (F j) 0 2 = 1 ∧ letters law (F i) (F j) 0 2 = 2 ∧
        (offsets law (F i) (F j) 0 2).reading (F i) (F j) (report r hr lt) = 1 := by
  obtain ⟨F,inj,ph⟩ := phases law rfl
  refine ⟨F,inj,ph,fun i j => ?_⟩
  obtain ⟨w,z⟩ := two_marks inj ph i j
  exact ⟨w,z,bits_per_letter inj ph hr lt rat i j (offsets_valid (by rw [w]; norm_num))⟩

private theorem unit_error {F : Bit → ℕ} (inj : Function.Injective F)
    (ph : ∀ i, ∀ᵐ x ∂noise, law.state (mark i x) = F i) (i : Bit) :
    Centre.error law (F i) 1 = 1/4 := by
  have eq : (fun x => |Centre.centred law (F i) 1 x|) = fun _ => (1:ℝ)/2 := by
    funext x
    delta Centre.centred Average.avg Drift.total Centre.flag
    rw [Alternating.marginal rfl inj ph]
    simp only [Finset.sum_range_one,Function.iterate_zero_apply,Nat.cast_one,div_one]
    by_cases h : x ∈ law.cell (F i)
    · rw [Set.indicator_of_mem h]
      norm_num
    · rw [Set.indicator_of_notMem h]
      norm_num
  delta Centre.error
  rw [eq,integral_const]
  norm_num

/-- Neither bound permits a smaller universal coefficient than one half. -/
theorem attained :
    ∃ s ∈ law.active, ∃ t ∈ law.active, s ≠ t ∧
      Centre.bound law s t 1 = 1/4 ∧
      |visits law s t 0 1 - share law s t| = Centre.bound law s t 1 ∧
      |letters law s t 0 1 - share law s t| = Centre.bound law s t 1 := by
  obtain ⟨F,inj,ph⟩ := phases law rfl
  refine ⟨F 0,Alternating.active rfl inj ph 0,F 1,Alternating.active rfl inj ph 1,
    inj.ne (by decide),?_⟩
  delta Centre.bound visits letters pairs length share
  simp only [unit_error inj ph,min_self,Alternating.marginal rfl inj ph,
    Finset.sum_product,Finset.sum_range_one,Alternating.mass rfl inj ph]
  norm_num

end CutOverlaps.History.Junction.Witness.Windows.Lengths
end
