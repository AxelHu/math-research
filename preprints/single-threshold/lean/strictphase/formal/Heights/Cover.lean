import Heights.Laws

/-! # Two heights agree off a small set -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Shade

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable {μ : S → Measure X} {ν : Measure X} (Z : Images P H μ ν)

/-- The same images, with an arbitrary shift of the barrier. -/
def shift (Z : Images P H μ ν) (L : ℝ) : Images P (lift H L) μ ν where
  act := Z.act
  cont := Z.cont
  push := Z.push
  expand s i C hc := by
    simpa only [lift,add_sub_add_right_eq_sub] using Z.expand s i C hc

def shade (Z : Images P H μ ν) (K : Set X) (L : ℝ) (s : S) :=
  ⋃ n, (shift Z L).cover K n s

lemma visible (hk : IsCompact K) (L : ℝ) (s : S) :
    MeasurableSet (shade Z K L s) :=
  MeasurableSet.iUnion fun n ↦ ((shift Z L).compact hk n s).measurableSet

omit [BorelSpace X] in
lemma grows (Z : Images P H μ ν) (K : Set X) (s : S) :
    Monotone (fun n ↦ Z.cover K n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    simp only [Images.cover]
    split
    · exact empty_subset _
    · exact le_rfl
  | succ n ih =>
    simp only [Images.cover]
    split
    · exact iUnion_mono fun _ ↦ image_mono (ih _)
    · exact le_rfl

omit [BorelSpace X] in
lemma small [IsFiniteMeasureOnCompacts ν] (hk : IsCompact K) (L : ℝ) (s : S) :
    ν (shade Z K L s) ≤ ENNReal.ofReal (exp (-lift H L s) * ν.real K) := by
  unfold shade
  rw [(grows (shift Z L) K s).directed_le.measure_iUnion]
  apply iSup_le
  intro n
  rw [← ENNReal.ofReal_toReal
    (((shift Z L).compact hk n s).measure_lt_top (μ := ν)).ne]
  exact ENNReal.ofReal_le_ofReal ((shift Z L).volume hk n s)

end Shade

section Remainder

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable (T : Trap A K ρ) (w : Walk P H M D J)
    (R : Family P H M D L A K B) (Y : Family P H M D U A K W)

omit [BorelSpace X] [MetricSpace X] in
lemma whole {m n : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (h : m ≤ n) (he : MeasurableSet E) :
    n.real E - m.real E ≤ n.real univ - m.real univ := by
  have hh : m.real Eᶜ ≤ n.real Eᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.mp h _)
  rw [measureReal_compl he,measureReal_compl he] at hh
  linarith only [hh]

include T w R Y in
lemma extra (h : L ≤ U) (hs : 0 < lift H L s) (he : MeasurableSet E) :
    (W s).real E - (B s).real E ≤ U-L+2*D+J := by
  haveI := R.finite s
  haveI := Y.finite s
  have hh := whole (order T w R Y h s) he
  rw [R.mass s,Y.mass s] at hh
  exact hh.trans (between w hs h)

def Fades (P : Chain S I) (H : S → ℝ) :=
  ∀ L s, 0 < lift H L s → ∀ ε : ℝ, 0 < ε → ∃ n, P.live (lift H L) n s ≤ ε

include w in
theorem fades {b : ℕ} {v : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t ↦ (M t - M s)^2) b s) (hv : 0 < v) :
    Fades P H := by
  intro L s hs ε he
  refine walk_survives_rarely (lifted w L) (b := b) ?_ hv s hs he
  intro t
  rw [block_lift]
  exact var _

end Remainder

section Cutoff

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable {μ : S → Measure X} {ν : Measure X} (Z : Images P H μ ν)
variable (T : Trap Z.act K ρ) (w : Walk P H M D J)
    (R : Family P H M D L Z.act K B) (Y : Family P H M D U Z.act K W)

include T w R Y

theorem residue (h : L ≤ U) (s : S) (n : ℕ) (he : MeasurableSet E)
    (ho : ∀ x ∈ (shift Z L).cover K n s, x ∉ E) :
    (W s).real E - (B s).real E ≤ (U-L+2*D+J) * P.live (lift H L) n s := by
  induction n generalizing s E with
  | zero =>
    by_cases hs : 0 < lift H L s
    · simpa only [Chain.live,if_pos hs,mul_one] using extra T w R Y h hs he
    simp only [Images.cover,if_neg hs] at ho
    rw [misses R s ho,misses Y s ho]
    simp only [Chain.live,if_neg hs,mul_zero,sub_self,le_rfl]
  | succ n ih =>
    by_cases hl : 0 < lift H L s
    · have hu : 0 < lift H U s := hl.trans_le (add_le_add_right h _)
      rw [Y.push s hu _ he,R.push s hl _ he,← Finset.sum_sub_distrib]
      simp only [Images.cover,if_pos hl] at ho
      simp only [Chain.live,if_pos hl]
      rw [← P.step_smul]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (P.nonneg s i)
      refine ih _ ((Z.cont s i).measurable he) ?_
      intro x hx hx'
      exact ho (Z.act s i x) (mem_iUnion.mpr ⟨i,x,hx,rfl⟩) hx'
    simp only [Images.cover,if_neg hl] at ho
    rw [misses R s ho,misses Y s ho]
    simp only [Chain.live,if_neg hl,mul_zero,sub_self,le_rfl]

theorem outside (hs : Fades P H) (h : L ≤ U) (s : S)
    (he : MeasurableSet E) (ho : E ⊆ (shade Z K L s)ᶜ) : W s E = B s E := by
  haveI := R.finite s
  haveI := Y.finite s
  apply le_antisymm _ (Measure.le_iff'.mp (order T w R Y h s) _)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (W s).real E ≤ (B s).real E
  by_cases hl : 0 < lift H L s
  · refine le_of_forall_pos_le_add fun ε hp ↦ ?_
    let c := U-L+2*D+J
    have hc : 0 ≤ c := by unfold c; linarith only [h,w.D0,w.J0]
    obtain ⟨n,hn⟩ := hs L s hl (ε/(c+1)) (by positivity)
    have hr := residue Z T w R Y h s n he fun x hx hx' ↦
      ho hx' (mem_iUnion.mpr ⟨n,hx⟩)
    have hh := mul_le_mul_of_nonneg_left hn hc
    have hg : c * (ε/(c+1)) ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < c+1)]
      linarith
    exact sub_le_iff_le_add'.mp (hr.trans (hh.trans hg))
  have hh : ∀ x ∈ K, x ∉ E := by
    intro x hx hx'
    apply ho hx'
    exact mem_iUnion.mpr ⟨0,by simpa only [Images.cover,if_neg hl] using hx⟩
  rw [misses Y s hh,misses R s hh]

end Cutoff

end Heights
end
