import MultiplicativeConvolutions.ProductCutRefinement
import MultiplicativeConvolutions.IndependentStoppedTails
import MultiplicativeConvolutions.NestedCylinderSublevel

/-! Exact stopped-calendar iteration. A witness on a bounded fresh
prefix in every genuine first-cut cell gives the power-law sublevel
estimate for the coded function. No independence between the retained
events at distinct times is assumed. -/
noncomputable section
namespace MultiplicativeConvolutions.StoppedCalendarPowerBound
open Set MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ProductCutRefinement
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.IndependentStoppedTails
open MultiplicativeConvolutions.NestedCylinderSublevel
open scoped ENNReal

variable {I : Type*} [Fintype I] {m : ℕ} [NeZero m]

def timeAt (t d : ℝ) (n : ℕ) : ℝ := t+n*d

theorem stopped_calendar_power_law
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (dur : I→Fin m→ℝ) {a b : ℝ} (ha : 0<a) (hA : ∀ i j,a≤dur i j)
    (hb : 0<b) (hB : ∀ i j,dur i j≤b)
    {t D : ℝ} (ht : 0≤t) (hD : 0<D) (L : ℕ) (hGap : b+(L:ℝ)*b≤D)
    (K : ℕ→I→ℕ) (hK : ∀ n i,timeAt t D n≤((K n i):ℝ)*a)
    {M : ℕ} (hM : 0<M) (F : (I→ℕ→Fin m)→ℝ) {k : ℝ} (hk : 0<k)
    {p : ℝ≥0∞} (hp : 0<p)
    (hLocal : ∀ n (w : JointKey m (K n)),w∈jointGoodKeys dur ha hA (timeAt t D n) (K n) →
      ∃ G : Finset (I→Fin L→Fin m),
        p≤(Measure.pi (fun i=>law (μ i))) (⋃ w∈G,jointCell w) ∧
        ∀ x∈jointStopCell w,
          jointKeyTail w x∈⋃ v∈G,jointCell v →
            k*Real.exp (-(M:ℝ)*timeAt t D n)≤|F x|) :
    ∃ α C c : ℝ,0<α ∧ 0<C ∧ 0<c ∧
      ∀ u,0<u → u<c → (Measure.pi (fun i=>law (μ i))).real {x | |F x|≤u}≤C*u^α := by
  classical
  let P := Measure.pi (fun i=>law (μ i))
  let J (n : ℕ) := jointGoodKeys dur ha hA (timeAt t D n) (K n)
  let Cells (n : ℕ) (w : JointKey m (K n)) := jointStopCell w
  let W (n : ℕ) (w : JointKey m (K n)) : Finset (I→Fin L→Fin m) :=
    if h : w∈J n then (hLocal n w h).choose else ∅
  let TailGood (n : ℕ) (w : JointKey m (K n)) : Set (I→ℕ→Fin m) := ⋃ v∈W n w,jointCell v
  let G (n : ℕ) (w : JointKey m (K n)) := Cells n w∩(jointKeyTail w ⁻¹' TailGood n w)
  have mass (n : ℕ) (w : JointKey m (K n)) (hw : w∈J n) : p≤P (TailGood n w) := by
    simpa only [TailGood,W,dif_pos hw] using (hLocal n w hw).choose_spec.1
  have large (n : ℕ) (w : JointKey m (K n)) (hw : w∈J n) (x : I→ℕ→Fin m)
      (hx : x∈G n w) : k*Real.exp (-(M:ℝ)*timeAt t D n)≤|F x| := by
    exact (hLocal n w hw).choose_spec.2 x hx.1 (by simpa only [TailGood,W,dif_pos hw] using hx.2)
  have hMeasTail (n : ℕ) (w : JointKey m (K n)) : MeasurableSet (TailGood n w) :=
    MeasurableSet.biUnion (W n w).countable_toSet (fun v _=>MeasurableSet.univ_pi (fun _=>measurable_cell _))
  have hTail (n : ℕ) (w : JointKey m (K n)) : Measurable (jointKeyTail w) :=
    measurable_pi_lambda _ (fun i=>(measurable_keyTail (w i).1.1).comp (measurable_pi_apply i))
  have hC (n : ℕ) (w : JointKey m (K n)) : MeasurableSet (Cells n w) :=
    MeasurableSet.univ_pi (fun _=>measurable_cell _)
  have hG (n : ℕ) (w : JointKey m (K n)) : MeasurableSet (G n w) :=
    (hC n w).inter (hTail n w (hMeasTail n w))
  let p0 := min p (ENNReal.ofReal (1/2))
  have hp0 : 0<p0 := lt_min hp (by positivity)
  have hpFin : p0≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  let r := p0.toReal
  have hr0 : 0<r := ENNReal.toReal_pos hp0.ne' hpFin
  have hr1 : r<1 := by
    have H := (ENNReal.toReal_le_toReal hpFin ENNReal.ofReal_ne_top).mpr
      (show p0≤ENNReal.ofReal (1/2) from min_le_right _ _)
    rw [ENNReal.toReal_ofReal (by norm_num : 0≤(1/2:ℝ))] at H
    linarith
  have hLoss (n : ℕ) (w : JointKey m (K n)) (hw : w∈J n) :
      r*P.real (Cells n w)≤P.real (G n w) := by
    have H : P (G n w)=P (Cells n w)*P (TailGood n w) :=
      joint_event_mass μ (fun i=>(w i).1.1) (fun i=>(w i).2) (hMeasTail n w)
    change r*(P (Cells n w)).toReal≤(P (G n w)).toReal
    rw [H,ENNReal.toReal_mul]
    have HH := (ENNReal.toReal_le_toReal hpFin (measure_ne_top _ _)).mpr
      ((min_le_left p (ENNReal.ofReal (1/2))).trans (mass n w hw))
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left HH ENNReal.toReal_nonneg
  have hCover (n : ℕ) (x : I→ℕ→Fin m) : ∃ w∈J n,x∈Cells n w := by
    have H : x∈⋃ w∈J n,Cells n w := by rw [(joint_cut_partition dur ha hA (hK n)).1]; trivial
    simpa only [Set.mem_iUnion,exists_prop] using H
  have hPart (n : ℕ) : Set.PairwiseDisjoint (J n:Set (JointKey m (K n))) (Cells n) :=
    (joint_cut_partition dur ha hA (hK n)).2
  have hRefine (n : ℕ) (w : JointKey m (K (n+1))) (hw : w∈J (n+1))
      (x : I→ℕ→Fin m) (hx : x∈Cells (n+1) w) (y : I→ℕ→Fin m) (hy : y∈Cells (n+1) w)
      (v : JointKey m (K n)) (hv : v∈J n) :
      (x∈Cells n v ↔ y∈Cells n v) ∧ (x∈G n v ↔ y∈G n v) := by
    have htN : 0≤timeAt t D n := by dsimp [timeAt]; positivity
    have hGapN : timeAt t D n+b+(L:ℝ)*b≤timeAt t D (n+1) := by
      simp only [timeAt,Nat.cast_succ]; nlinarith only [hGap]
    exact late_cells_refine_product_masks dur ha hA hb hB htN hGapN hv hw hx hy (W n v)
  let q := Real.exp (-(M:ℝ)*D)
  let c := k*Real.exp (-(M:ℝ)*t)
  have hq0 : 0<q := Real.exp_pos _
  have hM' : 0<(M:ℝ) := by exact_mod_cast hM
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hM') hD)
  have hc : 0<c := by dsimp [c]; positivity
  have he (n : ℕ) : c*q^n=k*Real.exp (-(M:ℝ)*timeAt t D n) := by
    dsimp [c,q,timeAt]
    rw [←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
    congr 2
    ring
  obtain ⟨α,C,hα,hC0,H⟩ := power_bound_from_nested_cells P F J Cells G
    hq0 hq1 hr0 hr1 hc zero_lt_one (by rw [probReal_univ]) hCover hPart
    (fun n w _=>hC n w) (fun n w _=>hG n w) (fun _ _ _=>inter_subset_left) hLoss
    (fun n w hw x hx=>by rw [he]; exact large n w hw x hx) hRefine
  exact ⟨α,C,c,hα,hC0,hc,H⟩


end MultiplicativeConvolutions.StoppedCalendarPowerBound
