import ConditionalPowers.MeasureLabelEntropy
import ConditionalPowers.FibreMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval

/-! Exact local dimension gives the required lower entropy rate for a
fixed finite observation geometry. Compact-family uniformity is a
separate assertion. -/
noncomputable section
namespace ConditionalPowers.EntropyLower
open MeasureTheory Finset Set Filter Real Topology Metric FibreMeasure
open MeasureLabelEntropy EntropyFromLabels
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem positive_label_probability {I : Type*} [Fintype I] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X→I) :
    ∀ᵐ x ∂μ,0<labelProbability μ f (f x) := by
  have h (i : I) : ∀ᵐ x ∂μ, f x=i → 0<labelProbability μ f i := by
    by_cases hi : 0<labelProbability μ f i
    · exact ae_of_all _ (fun _ _ => hi)
    · have h0 : μ (f⁻¹' {i})=0 := by
        have hN : 0≤labelProbability μ f i := ENNReal.toReal_nonneg
        have hh := (le_of_not_gt hi).antisymm hN
        exact ((ENNReal.toReal_eq_zero_iff (μ (f⁻¹' {i}))).mp hh).resolve_right (measure_ne_top _ _)
      refine ae_iff.mpr (measure_mono_null ?_ h0)
      intro x hx
      have hx' : ¬(f x=i → 0<labelProbability μ f i) := hx
      exact mem_singleton_iff.mpr (by_contra fun hne => hx' (False.elim ∘ hne))
  exact (ae_all_iff.mpr h).mono fun x hx=>hx _ rfl

theorem entropy_of_small_labels {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X→I) (hf : Measurable f) {u : ℝ} :
    u*μ.real {x | 0<labelProbability μ f (f x) ∧ labelProbability μ f (f x)≤exp (-u)}
       ≤∑ i,sh (labelProbability μ f i) := by
  classical
  let p := labelProbability μ f
  let E := {x | 0<p (f x) ∧ p (f x)≤exp (-u)}
  have hP : Measurable (fun x=>p (f x)) := (measurable_of_finite p).comp hf
  have hMeas : MeasurableSet E := (measurableSet_lt measurable_const hP).inter
    (measurableSet_le hP measurable_const)
  have hFib (i : I) : μ.real (E ∩ (f⁻¹' {i})) =
      if 0<p i ∧ p i≤exp (-u) then p i else 0 := by
    by_cases hi : 0<p i ∧ p i≤exp (-u)
    · rw [if_pos hi]
      have ex : E ∩ f⁻¹' {i}=f⁻¹' {i} := by
        ext x
        have h (hx : f x=i) : x∈E := by simpa only [E,mem_setOf_eq,hx] using hi
        exact ⟨fun hx=>hx.2,fun hx=>⟨h hx,hx⟩⟩
      rw [ex]
      rfl
    · rw [if_neg hi]
      have ex : E ∩ f⁻¹' {i}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h : f x=i := hx.2
        have H : 0<p (f x) ∧ p (f x)≤exp (-u) := hx.1
        exact hi (h ▸ H)
      rw [ex,measureReal_empty]
  have hp₀ (i : I) : 0≤p i := ENNReal.toReal_nonneg
  have hp₁ (i : I) : p i≤1 := by
    unfold p labelProbability
    simpa only [probReal_univ] using (measureReal_mono (subset_univ (f⁻¹' {i})) (measure_ne_top μ _))
  have hPoint (i : I) :
      u*(if 0<p i ∧ p i≤exp (-u) then p i else 0)≤sh (p i) := by
    split
    · rename_i hi
      have h := (log_le_log_iff hi.1 (exp_pos _)).mpr hi.2
      rw [log_exp] at h
      unfold sh
      nlinarith only [mul_le_mul_of_nonneg_left h (hp₀ i)]
    · simpa only [mul_zero] using sh_nonneg _ (hp₀ i) (hp₁ i)
  change u*μ.real E≤_
  rw [← sum_measured_fibers μ f hf E hMeas,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>by rw [hFib]; exact hPoint i

theorem measure_of_eventually_good (μ : Measure X) [IsProbabilityMeasure μ]
    (G : ℕ→Set X) (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x∈G n) {c : ℝ} (hc : c<1) :
    ∀ᶠ n in atTop, c<μ.real (G n) := by
  let S (n : ℕ) := {x | ∀ m≥n,x∈G m}
  have hMono : Monotone S := fun n m hnm x hx j hj=>hx j (hnm.trans hj)
  have hS : ∀ᵐ x ∂μ,x∈⋃ n,S n := h.mono fun x hx=>by
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hE : (⋃ n,S n) =ᵐ[μ] (univ : Set X) := hS.mono fun x hx=>by
    apply propext
    exact ⟨fun _ => Set.mem_univ x,fun _=>hx⟩
  have hU : μ (⋃ n,S n)=1 := by rw [measure_congr hE,measure_univ]
  have lim := tendsto_measure_iUnion_atTop (μ:=μ) hMono
  rw [hU] at lim
  have lim' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp lim
  have hlt : c<(1:ℝ≥0∞).toReal := by simpa only [ENNReal.toReal_one] using hc
  filter_upwards [lim'.eventually_const_lt hlt] with n hn
  exact hn.trans_le (measureReal_mono (fun x hx=>hx n le_rfl) (measure_ne_top _ _))

theorem eventual_entropy_of_small_labels {I : ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,MeasurableSpace (I n)]
    [∀ n,MeasurableSingletonClass (I n)] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ∀ n,X→I n) (hf : ∀ n,Measurable (f n)) {a c : ℝ} (ha : 0≤a) (hc : c<1)
    (hBall : ∀ᵐ x ∂μ,∀ᶠ n in atTop, labelProbability μ (f n) (f n x)≤exp (-a*n)) :
    ∀ᶠ n in atTop, a*n*c≤∑ i,sh (labelProbability μ (f n) i) := by
  let G (n : ℕ) := {x | 0<labelProbability μ (f n) (f n x) ∧
                          labelProbability μ (f n) (f n x)≤exp (-(a*n))}
  have hP : ∀ᵐ x ∂μ, ∀ n,0<labelProbability μ (f n) (f n x) :=
    ae_all_iff.mpr fun n=>positive_label_probability μ (f n)
  have hG : ∀ᵐ x ∂μ,∀ᶠ n in atTop,x∈G n := by
    filter_upwards [hP,hBall] with x hx hp
    exact hp.mono fun n hn=>⟨hx n,by simpa only [neg_mul] using hn⟩
  filter_upwards [measure_of_eventually_good μ G hG hc] with n hn
  exact (mul_le_mul_of_nonneg_left hn.le (by positivity : 0≤a*n)).trans
    (entropy_of_small_labels μ (f n) (hf n))

section Metric
variable [MetricSpace X] [HereditarilyLindelofSpace X]

/-- At a fixed observation, exact dimension gives any strict entropy
slope below the dimension. The cells may have a fixed bounded diameter
constant in scale e^{-n}, and are the actual measured cells. -/
theorem exact_dimension_entropy {I : ℕ→Type*}
    [∀ n,Fintype (I n)] [∀ n,MeasurableSpace (I n)]
    [∀ n,MeasurableSingletonClass (I n)] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ∀ n,X→I n) (hf : ∀ n,Measurable (f n)) {C d a c : ℝ}
    (hC : 0<C) (ha : 0≤a) (had : a<d) (hc : c<1)
    (hDim : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] (0:ℝ)) (𝓝 d))
    (S : Set X) (hS : ∀ᵐ x ∂μ,x∈S)
    (hFib : ∀ n, ∀ x∈S,((f n)⁻¹' {f n x})∩S⊆ball x (C*exp (-(n:ℝ)))) :
    ∀ᶠ n in atTop, a*n*c≤∑ i,sh (labelProbability μ (f n) i) := by
  let b := (a+d)/2
  have hab : a<b := by dsimp only [b]; linarith
  have hbd : b<d := by dsimp only [b]; linarith
  let r (n : ℕ) := C*exp (-(n:ℝ))
  have hRN : Tendsto r atTop (𝓝 0) := by
    have hNat : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hn := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hNat)
    simpa only [r,mul_zero,Function.comp_apply] using hn.const_mul C
  have hRP (n : ℕ) : 0<r n := by dsimp only [r]; positivity
  have hRS : Tendsto r atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hRN,Eventually.of_forall hRP⟩
  have hRlt : ∀ᶠ n in atTop,r n<1 := hRN.eventually_lt_const zero_lt_one
  have hNL : ∀ᶠ n : ℕ in atTop, b*log C≤(b-a)*n := by
    have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
    filter_upwards [(tendsto_atTop.1 ht) (b*log C/(b-a))] with n hn
    simpa only [mul_comm (b-a)] using (div_le_iff₀ (sub_pos.mpr hab)).mp hn
  have hSup : ∀ᵐ x ∂μ,x∈μ.support := μ.support_mem_ae
  apply eventual_entropy_of_small_labels μ f hf ha hc
  filter_upwards [hDim,hSup,hS] with x hx hs hxS
  have hLT := (hx.comp hRS).eventually_const_lt hbd
  filter_upwards [hLT,hRlt,hNL] with n hn hnr hN
  have hCell : labelProbability μ (f n) (f n x)≤μ.real (ball x (r n)) := by
    have hEq : (μ.real (((f n)⁻¹' {f n x})∩S))=labelProbability μ (f n) (f n x) := by
      unfold labelProbability Measure.real
      rw [Set.inter_comm,Measure.measure_inter_eq_of_ae hS]
    rw [← hEq]
    exact measureReal_mono (μ:=μ) (hFib n x hxS) (measure_ne_top μ _)
  refine hCell.trans ?_
  have hp : 0<μ.real (ball x (r n)) := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall _).mp hs _ (ball_mem_nhds _ (hRP n))).ne'
    (measure_ne_top _ _)
  have hm : log (μ.real (ball x (r n))) ≤ b*log (r n) := by
    have hLog := Real.log_neg (hRP n) hnr
    change b<log (μ.real (ball x (r n)))/log (r n) at hn
    exact ((lt_div_iff_of_neg hLog).mp hn).le
  rw [← exp_log hp]
  apply exp_le_exp.mpr
  refine hm.trans ?_
  have e : log (r n)=log C-(n:ℝ) := by
    unfold r
    rw [log_mul hC.ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]
  rw [e]
  nlinarith only [hN]

end Metric

section Grid
variable {J : Type*} [Fintype J]

def gridLimit (D : ℝ) (n : ℕ) : ℕ := ⌈exp (n:ℝ)*D⌉₊

def Grid (L : ℕ) := ↥(Set.Icc (-(L:ℤ)) (L:ℤ))

instance (L : ℕ) : Fintype (Grid L) := by unfold Grid; infer_instance
instance (L : ℕ) : MeasurableSpace (Grid L) := by unfold Grid; infer_instance
instance (L : ℕ) : MeasurableSingletonClass (Grid L) where
  measurableSet_singleton x := by
    have e : ({x}:Set (Grid L))=(Subtype.val : Grid L→ℤ) ⁻¹' {x.val} := by
      ext y
      rw [Set.mem_singleton_iff]
      change y=x ↔ (y.val:ℤ)=x.val
      exact ⟨fun h=>congrArg Subtype.val h, Subtype.ext⟩
    rw [e]
    exact measurable_subtype_coe (measurableSet_singleton _)

def clippedGrid (L : ℕ) (x : ℝ) : Grid L :=
  ⟨max (-(L:ℤ)) (min (L:ℤ) ⌊x⌋), le_max_left _ _,
    max_le (by omega) (min_le_left _ _)⟩

theorem clippedGrid_eq {L : ℕ} {x : ℝ} (h : |x|≤(L:ℝ)) :
    (clippedGrid L x).val=⌊x⌋ := by
  have hx := abs_le.mp h
  have hLo : -(L:ℤ)≤⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx.1)
  have hHi : ⌊x⌋≤(L:ℤ) := calc
    ⌊x⌋ ≤ ⌊(L:ℝ)⌋ := Int.floor_le_floor hx.2
    _ = (L:ℤ) := Int.floor_natCast _
  simp only [clippedGrid,min_eq_right hHi,max_eq_right hLo]

omit [Fintype J] in
def gridObservation (D : ℝ) (n : ℕ) (x : J→ℝ) : J→Grid (gridLimit D n) :=
  fun j=>clippedGrid (gridLimit D n) (exp (n:ℝ)*x j)

omit [Fintype J] in
theorem grid_measurable (D : ℝ) (n : ℕ) :
    Measurable (gridObservation (J:=J) D n) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.subtype_mk
  have hf : Measurable (fun x : J→ℝ => ⌊exp (n:ℝ)*x j⌋) :=
    Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply j))
  exact measurable_const.max (measurable_const.min hf)

theorem grid_ball (D : ℝ) (n : ℕ) (x y : J→ℝ)
    (hx : ∀ j,|x j|≤D) (hy : ∀ j,|y j|≤D)
    (h : gridObservation D n x=gridObservation D n y) :
    dist y x<2*exp (-(n:ℝ)) := by
  classical
  have he : 0<exp (n:ℝ) := exp_pos _
  have hB (z : J→ℝ) (hz : ∀ j,|z j|≤D) (j : J) :
      |exp (n:ℝ)*z j|≤(gridLimit D n:ℝ) := by
    rw [abs_mul,abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left (hz j) he.le).trans (Nat.le_ceil _)
  have hRaw (j : J) : ⌊exp (n:ℝ)*x j⌋=⌊exp (n:ℝ)*y j⌋ := by
    have h1 := congrArg (fun f=> (f j).val) h
    simpa only [gridObservation,clippedGrid_eq (hB x hx j),clippedGrid_eq (hB y hy j)] using h1
  have hSame (j : J) : |exp (n:ℝ)*(y j-x j)|≤1 := by
    refine abs_le.mpr ⟨?_,?_⟩
    all_goals
      have a := Int.floor_le (exp (n:ℝ)*x j)
      have b := Int.lt_floor_add_one (exp (n:ℝ)*x j)
      have c := Int.floor_le (exp (n:ℝ)*y j)
      have d := Int.lt_floor_add_one (exp (n:ℝ)*y j)
      rw [← hRaw j] at c d
      rw [mul_sub]
      linarith only [a,b,c,d]
  have hNorm : ‖y-x‖≤exp (-(n:ℝ)) := by
    apply (pi_norm_le_iff_of_nonneg (exp_nonneg (-(n:ℝ)))).mpr
    intro j
    rw [Real.norm_eq_abs]
    change |y j-x j|≤_
    rw [exp_neg,←one_div]
    apply (le_div_iff₀ he).mpr
    simpa only [abs_mul,abs_of_pos he,mul_comm (exp (n:ℝ))] using hSame j
  rw [dist_eq_norm]
  exact hNorm.trans_lt (by linarith [exp_pos (-(n:ℝ))])

/-- This is the actual coordinatewise floor partition of the full
compactly supported law. The finite clipping outside a conull box
does not change any of its label probabilities. -/
theorem grid_entropy [DecidableEq J] (μ : Measure (J→ℝ)) [IsProbabilityMeasure μ]
    {D d a c : ℝ} (ha : 0≤a) (had : a<d) (hc : c<1)
    (hDim : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] (0:ℝ)) (𝓝 d))
    (hBox : ∀ᵐ x ∂μ, ∀ j,|x j|≤D) :
    ∀ᶠ n in atTop, a*n*c≤∑ i,sh (labelProbability μ (gridObservation D n) i) := by
  classical
  let S := {x : J→ℝ | ∀ j,|x j|≤D}
  apply exact_dimension_entropy μ (gridObservation D) (grid_measurable D)
    (C:=2) (by norm_num) ha had hc hDim S hBox
  intro n x hx y hy
  apply mem_ball.mpr
  exact grid_ball D n x y hx hy.2 (by exact (Set.mem_singleton_iff.mp hy.1).symm)

theorem grid_entropy_rate [DecidableEq J] (μ : Measure (J→ℝ)) [IsProbabilityMeasure μ]
    {D d a : ℝ} (ha : 0≤a) (had : a<d)
    (hDim : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] (0:ℝ)) (𝓝 d))
    (hBox : ∀ᵐ x ∂μ, ∀ j,|x j|≤D) :
    ∀ᶠ n in atTop, a*n≤∑ i,sh (labelProbability μ (gridObservation D n) i) := by
  let b := (a+d)/2
  have hab : a<b := by dsimp only [b]; linarith
  have hb : 0<b := ha.trans_lt hab
  have hbd : b<d := by dsimp only [b]; linarith
  let c := a/b
  have hc : c<1 := (div_lt_iff₀ hb).mpr (by simpa using hab)
  have hbc : b*c=a := by dsimp only [c]; field_simp
  filter_upwards [grid_entropy μ hb.le hbd hc hDim hBox] with n hn
  have h : b*(n:ℝ)*c=a*n := by rw [mul_right_comm,hbc]
  simpa only [h] using hn

end Grid

#print axioms positive_label_probability
#print axioms entropy_of_small_labels
#print axioms measure_of_eventually_good
#print axioms eventual_entropy_of_small_labels
#print axioms exact_dimension_entropy
#print axioms grid_entropy
#print axioms grid_entropy_rate
end ConditionalPowers.EntropyLower
