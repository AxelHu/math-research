import SliceOscillations.Averages.Disk
import SliceOscillations.Averages.Mesh

/-! Along a subsequence whose tail angles converge, the true hit counts
have upper limit at most the length in the limiting direction times the
density at the original observation. The limiting direction may be exceptional. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Along

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open GPExceptionalDirections Mesh OffsetCount

theorem inside {v : Circle} {y : ℝ} {n : ℕ} {w : Word n} (hw : w ∈ hit v y univ n) :
    address v y w ∈ N (v * spin n) := by
  have a := hit_iff.mp hw
  rw [Y_eq] at a
  obtain ⟨z,hz,rfl⟩ := a
  rw [address,branch,OffsetCount.base,add_sub_cancel_left,mul_div_cancel_left₀ _ (rad_pos n).ne']
  exact hz

def scan (v : Circle) (y h : ℝ) (F : Finset ℤ) (n : ℕ) :=
  ∑ i ∈ F, Offsets.interval v y (node h i) (node h (i+1)) n

theorem upper {v : Circle} (y : ℝ) {n : ℕ} {h : ℝ} {F : Finset ℤ}
    (sub : N (v * spin n) ⊆ ⋃ i ∈ F, block h i) :
    budget v n y ≤ ENNReal.ofReal (scan v y h F n) := by
  classical
  let W (i : ℤ) := selected v y ((node h i + node h (i+1))/2)
    ((node h (i+1) - node h i)/2) n
  have a : hit v y univ n ⊆ F.biUnion W := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub (inside hw))
    obtain ⟨hi',e⟩ := mem_iUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨i,hi',Offsets.selected_iff.mpr e⟩
  have b : (count v y univ n : ℝ) ≤ ∑ i ∈ F, ((W i).card:ℝ) := by
    exact_mod_cast ((Finset.card_le_card a).trans Finset.card_biUnion_le)
  unfold budget localBudget weight scan Offsets.interval OffsetCount.mass
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left b (by positivity))

theorem scan_limit {v : Circle} {y : ℝ} (law : Intervals.Law v y)
    {h : ℝ} (hh : 0 < h) (F : Finset ℤ) :
    Tendsto (scan v y h F) atTop (𝓝 ((∑ i ∈ F, (node h (i+1) - node h i)) *
      Offsets.density v y)) := by
  rw [Finset.sum_mul]
  exact tendsto_finset_sum F (fun i _ => law _ _ (Mesh.step hh i))

theorem outer {v u : Circle} {y : ℝ} (law : Intervals.Law v y)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (angle : Tendsto (fun j => v * spin (s j)) atTop (𝓝 u))
    {δ : ℝ≥0∞} (big : volume (N u) < δ) :
    limsup (fun j => budget v (s j) y) atTop ≤ δ * CommonLaw.density v y := by
  obtain ⟨U,sub,op,small⟩ := (N u).exists_isOpen_lt_of_lt δ (μ := volume) big
  have compact : IsCompact (N u) := tiny.compact.image (continuous_project u)
  obtain ⟨h,F,G,hh,go,ng,cover,inside⟩ := Mesh.cover compact op sub
  have shift : ∀ᶠ j in atTop, N (v * spin (s j)) ⊆ G :=
    angle.eventually (GPExceptionalTopology.stable tiny.compact go ng)
  have cmp : ∀ᶠ j in atTop, budget v (s j) y ≤ ENNReal.ofReal (scan v y h F (s j)) :=
    shift.mono fun _ e => upper y (e.trans cover)
  have limit := ENNReal.tendsto_ofReal ((scan_limit law hh F).comp hs)
  refine (limsup_le_limsup cmp).trans (limit.limsup_eq.trans_le ?_)
  have fin : volume U ≠ ∞ := (small.trans_le le_top).ne
  have b := Mesh.cost hh inside fin
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right b
    (show 0 ≤ Offsets.density v y from ENNReal.toReal_nonneg))) ?_
  rw [Offsets.density,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal fin]
  exact mul_le_mul' small.le ENNReal.ofReal_toReal_le

theorem limit {v u : Circle} {y : ℝ} (law : Intervals.Law v y)
    (finite : CommonLaw.density v y ≠ ∞) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (angle : Tendsto (fun j => v * spin (s j)) atTop (𝓝 u)) :
    limsup (fun j => budget v (s j) y) atTop ≤ volume (N u) * CommonLaw.density v y := by
  have fin : volume (N u) < ∞ := (N_length u).trans_lt (by norm_num)
  obtain ⟨d,_,bounds,conv⟩ := exists_seq_strictAnti_tendsto' fin
  exact ge_of_tendsto' (ENNReal.Tendsto.mul_const conv (Or.inr finite))
    (fun n => outer law hs angle (bounds n).1)

end SliceOscillations.Averages.Along
