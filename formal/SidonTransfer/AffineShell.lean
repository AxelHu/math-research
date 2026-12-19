import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Moments.Variance

/-! Two shared circle parameters remove the Fourier tent from shell selection.
Adding one common phase offset preserves all equal pair sums. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal
namespace SidonTransfer.Affine
abbrev Circle := AddCircle (1:ℝ)
abbrev Torus := Circle × Circle

def circle : Measure Circle := AddCircle.haarAddCircle
def law : Measure Torus := circle.prod circle
instance : IsProbabilityMeasure circle := by unfold circle; infer_instance
instance : circle.IsAddHaarMeasure := by unfold circle; infer_instance
instance : IsProbabilityMeasure law := by unfold law; infer_instance
instance : law.IsAddHaarMeasure := by unfold law; infer_instance

def phase (u : ℤ) (z : Torus) : Circle := u • z.1 + z.2

private lemma continuous_phase (u : ℤ) : Continuous (phase u) :=
  by unfold phase; fun_prop

def pairHom (u v : ℤ) : Torus →+ Torus where
  toFun z := (phase u z,phase v z)
  map_zero' := by simp [phase]
  map_add' x y := by
    apply Prod.ext <;> simp [phase,smul_add] <;> abel

lemma pair_surjective {u v : ℤ} (h : u ≠ v) : Surjective (pairHom u v) := by
  rintro ⟨a,b⟩
  obtain ⟨θ,hθ⟩ := DivisibleBy.surjective_smul Circle ℤ (sub_ne_zero.mpr h) (a-b)
  refine ⟨(θ,a-u • θ),?_⟩
  change (u • θ + (a-u • θ),v • θ + (a-u • θ)) = (a,b)
  apply Prod.ext
  · dsimp; abel
  · dsimp
    change (u-v) • θ = a-b at hθ
    rw [sub_smul] at hθ
    calc
      _ = a - (u • θ - v • θ) := by abel
      _ = b := by rw [hθ]; abel

theorem pair_preserves {u v : ℤ} (h : u ≠ v) :
    MeasurePreserving (fun z : Torus => (phase u z,phase v z)) law law := by
  have hc : Continuous (pairHom u v) := (continuous_phase u).prodMk (continuous_phase v)
  letI : (law.map (pairHom u v)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure law (pairHom u v) hc (pair_surjective h)
  letI : IsProbabilityMeasure (law.map (pairHom u v)) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  exact ⟨hc.measurable,
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (law.map (pairHom u v)) law⟩

theorem phase_preserves (u : ℤ) : MeasurePreserving (phase u) law circle := by
  have h := pair_preserves (u:=u) (v:=u+1) (by omega)
  exact (measurePreserving_fst (μ:=circle) (ν:=circle)).comp h

theorem phase_indep {u v : ℤ} (h : u ≠ v) :
    IndepFun (phase u) (phase v) law := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
      (continuous_phase u).measurable.aemeasurable (continuous_phase v).measurable.aemeasurable).2
  rw [(phase_preserves u).map_eq,(phase_preserves v).map_eq]
  exact (pair_preserves h).map_eq

theorem equal_sums {a b c d : ℤ} (h : a+b=c+d) (z : Torus) :
    phase a z + phase b z = phase c z + phase d z := by
  dsimp [phase]
  calc
    _ = (a+b) • z.1 + (z.2+z.2) := by rw [add_smul]; abel
    _ = (c+d) • z.1 + (z.2+z.2) := by rw [h]
    _ = _ := by rw [add_smul]; abel
def mark (S : Set Circle) (u : ℤ) (z : Torus) : ℝ :=
  S.indicator (fun _ => (1:ℝ)) (phase u z)

def count (U : Finset ℤ) (S : Set Circle) : Torus → ℝ := ∑ u ∈ U, mark S u

lemma mark_event (S : Set Circle) (u : ℤ) :
    mark S u = (phase u ⁻¹' S).indicator (fun _ => (1:ℝ)) := by
  classical
  funext z
  by_cases h : phase u z ∈ S <;> simp [mark,h]

lemma mark_lp {S : Set Circle} (hs : MeasurableSet S) (u : ℤ) :
    MemLp (mark S u) 2 law := by
  rw [mark_event]
  exact (memLp_const (1:ℝ)).indicator (hs.preimage (continuous_phase u).measurable)

lemma mark_mean {S : Set Circle} (hs : MeasurableSet S) (u : ℤ) :
    ∫ z, mark S u z ∂law = circle.real S := by
  rw [mark_event,integral_indicator_const _ (hs.preimage (continuous_phase u).measurable),
    smul_eq_mul,mul_one,measureReal_def,measureReal_def,
    (phase_preserves u).measure_preimage hs.nullMeasurableSet]

lemma mark_var {S : Set Circle} (hs : MeasurableSet S) (u : ℤ) :
    variance (mark S u) law = circle.real S*(1-circle.real S) := by
  have e : mark S u ^ 2 = mark S u := by
    classical
    funext z
    by_cases h : phase u z ∈ S <;> simp [Pi.pow_apply,mark,h]
  rw [variance_eq_sub (mark_lp hs u),e,mark_mean hs]
  ring

lemma mark_indep {S : Set Circle} (hs : MeasurableSet S) {u v : ℤ} (h : u≠v) :
    IndepFun (mark S u) (mark S v) law :=
  (phase_indep h).comp (measurable_const.indicator hs) (measurable_const.indicator hs)

lemma count_mean (U : Finset ℤ) {S : Set Circle} (hs : MeasurableSet S) :
    ∫ z, count U S z ∂law = (U.card:ℝ)*circle.real S := by
  simp only [count,Finset.sum_apply]
  rw [integral_finset_sum U (fun i _ => (mark_lp hs i).integrable (by norm_num))]
  simp [mark_mean hs]

lemma count_var (U : Finset ℤ) {S : Set Circle} (hs : MeasurableSet S) :
    variance (count U S) law = U.card*(circle.real S*(1-circle.real S)) := by
  rw [count,IndepFun.variance_sum (fun i _ => mark_lp hs i)
      (fun _ _ _ _ h => mark_indep hs h)]
  simp [mark_var hs]

theorem occupancy (U : Finset ℤ) (hu : U.Nonempty) {S : Set Circle}
    (hs : MeasurableSet S) (hw : 0 < circle.real S) :
    law {z | count U S z < (U.card:ℝ) * circle.real S/2} ≤
      ENNReal.ofReal (4*(1-circle.real S)/(U.card*circle.real S)) := by
  have hn : (0:ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hu
  let c := (U.card:ℝ)*circle.real S/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hL : MemLp (count U S) 2 law := memLp_finset_sum' U (fun i _ => mark_lp hs i)
  have dev := meas_ge_le_variance_div_sq hL hc
  rw [count_mean U hs,count_var U hs] at dev
  refine (measure_mono (t := {z | c ≤ |count U S z - (U.card:ℝ)*circle.real S|}) ?_).trans ?_
  · intro z hz
    change count U S z < c at hz
    change c ≤ |count U S z - (U.card:ℝ)*circle.real S|
    refine (le_trans ?_ (neg_le_abs _))
    dsimp [c] at hz ⊢
    linarith
  · convert dev using 2
    dsimp [c]
    field_simp
    ring



noncomputable def selected (U : Finset ℤ) (S : Set Circle) (z : Torus) : Finset ℤ := by
  classical
  exact U.filter (fun k => phase k z ∈ S)

lemma count_eq_card (U : Finset ℤ) (S : Set Circle) (z : Torus) :
    count U S z = ((selected U S z).card : ℝ) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [selected,count]
  | @insert a U ha ih =>
    by_cases h : phase a z ∈ S <;>
      simp [selected,count,ha,h,mark,Finset.sum_apply,Finset.filter_insert,add_comm] at ih ⊢ <;> exact ih

/-- A single common affine phase pair works eventually on every marked scale.
No independence assumption about different scales is required. -/
theorem simultaneous (J : Set ℕ) (U : ℕ → Finset ℤ) (S : ℕ → Set Circle)
    (hu : ∀ j ∈ J, (U j).Nonempty) (hs : ∀ j ∈ J, MeasurableSet (S j))
    (hw : ∀ j ∈ J, 0 < circle.real (S j))
    (hsumm : (∑' j, J.indicator
      (fun i => ENNReal.ofReal (4*(1-circle.real (S i))/((U i).card*circle.real (S i)))) j) ≠ ∞) :
    ∃ z : Torus, ∀ᶠ (j : ℕ) in Filter.atTop, j ∈ J →
      (U j).card * circle.real (S j) / 2 ≤ ((selected (U j) (S j) z).card : ℝ) := by
  classical
  let bad (j : ℕ) : Set Torus :=
    {z | j ∈ J ∧ count (U j) (S j) z < (U j).card * circle.real (S j) / 2}
  have bd (j : ℕ) : law (bad j) ≤ J.indicator
      (fun i => ENNReal.ofReal (4*(1-circle.real (S i))/((U i).card*circle.real (S i)))) j := by
    by_cases hj : j ∈ J
    · rw [Set.indicator_of_mem hj]
      exact (measure_mono (fun z hz => hz.2)).trans (occupancy (U j) (hu j hj) (hs j hj) (hw j hj))
    · simp [bad,hj]
  have hf : (∑' j, law (bad j)) ≠ ∞ := ne_top_of_le_ne_top hsumm (ENNReal.tsum_le_tsum bd)
  obtain ⟨z,hz⟩ := (ae_eventually_notMem hf).exists
  refine ⟨z,?_⟩
  filter_upwards [hz] with j hj
  intro hjJ
  rw [← count_eq_card]
  exact le_of_not_gt (fun hlt => hj ⟨hjJ,hlt⟩)


/-- No summability premise is needed on the subset of scales whose expected
occupancy is at least (j+1)^2.  This includes the paper's large dyadic shells
eventually, with ample room. -/
theorem large_scales (U : ℕ → Finset ℤ) (S : ℕ → Set Circle)
    (hs : ∀ j, MeasurableSet (S j)) :
    ∃ z : Torus, ∀ᶠ (j : ℕ) in Filter.atTop,
      ((j:ℝ)+1)^2 ≤ (U j).card * circle.real (S j) →
      (U j).card * circle.real (S j) / 2 ≤ ((selected (U j) (S j) z).card : ℝ) := by
  let J := {j : ℕ | ((j:ℝ)+1)^2 ≤ (U j).card * circle.real (S j)}
  have hpos {j} (hj : j ∈ J) : 0 < (U j).card * circle.real (S j) := by
    exact lt_of_lt_of_le (by positivity : (0:ℝ) < ((j:ℝ)+1)^2) hj
  have hw {j} (hj : j ∈ J) : 0 < circle.real (S j) := by
    exact pos_of_mul_pos_right (hpos hj) (by positivity)
  have hu {j} (hj : j ∈ J) : (U j).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast pos_of_mul_pos_left (hpos hj) (hw hj).le
  let g : ℕ → ℝ := fun j => 4 / ((j:ℝ)+1)^2
  have gs : Summable g := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow (p:=2) |>.2 (by decide))
    simpa [g,mul_div_assoc] using h.mul_left 4
  have gf : (∑' j, ENNReal.ofReal (g j)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => show 0 ≤ g j by dsimp [g]; positivity) gs]
    exact ENNReal.ofReal_ne_top
  apply simultaneous J U S (fun _ hj => hu hj) (fun j _ => hs j) (fun _ hj => hw hj)
  apply ne_top_of_le_ne_top gf (ENNReal.tsum_le_tsum (fun j => ?_))
  classical
  by_cases hj : j ∈ J
  · rw [Set.indicator_of_mem hj]
    apply ENNReal.ofReal_le_ofReal
    have a : 4*(1-circle.real (S j)) ≤ 4 := by linarith [(hw hj).le]
    exact (div_le_div_of_nonneg_right a (hpos hj).le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hj)
  · simp [hj]

end SidonTransfer.Affine
