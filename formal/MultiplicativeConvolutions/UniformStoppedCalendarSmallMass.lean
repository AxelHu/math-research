import MultiplicativeConvolutions.StoppedCalendarPowerBound

/-! Deterministic finite-scale bounds for the stopped partition iteration.
The scale and probability constants are independent of the chosen observable. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformStoppedCalendarSmallMass
open Set MeasureTheory MeasureTheory.Measure Finset
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ProductCutRefinement
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.IndependentStoppedTails
open MultiplicativeConvolutions.NestedCylinderSublevel
open MultiplicativeConvolutions.StoppedCalendarPowerBound
open MultiplicativeConvolutions.PartitionSublevelIteration
open MultiplicativeConvolutions.GeometricSublevelIteration
open scoped ENNReal

section Geometric
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
theorem partition_bound_at_scale {I : ℕ→Type*}
    (f : X→ℝ) (K : Set X) (A : ℕ→Set X) (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X)
    {c q p B : ℝ} (hq0 : 0<q) (hq1 : q<1) (hp1 : p<1) (hc : 0<c)
    (h0 : μ.real (A 0)≤B) (hK : K⊆A 0)
    (hCover : ∀ n,A n=⋃ j∈J n,C n j)
    (hDisj : ∀ n,Set.PairwiseDisjoint (J n:Set (I n)) (C n))
    (hC : ∀ n j,j∈J n → MeasurableSet (C n j))
    (hG : ∀ n j,j∈J n → MeasurableSet (G n j))
    (hSub : ∀ n j,j∈J n → G n j⊆C n j)
    (hMass : ∀ n j,j∈J n → p*μ.real (C n j)≤μ.real (G n j))
    (hNext : ∀ n,A (n+1)=A n\(⋃ j∈J n,G n j))
    (hLarge : ∀ n j,j∈J n → ∀ x∈G n j,c*q^n≤|f x|) :
    ∀ n u,0<u → u<c*q^n → μ.real {x∈K | |f x|≤u}≤B*(1-p)^n := by
  have hStep (n : ℕ) : μ.real (A (n+1))≤(1-p)*μ.real (A n) := by
    rw [hNext]
    exact partition_loss μ (J n) (C n) (G n) (hCover n) (hDisj n) (hC n) (hG n) (hSub n) (hMass n)
  have hRetain (n : ℕ) (u : ℝ) (hu : 0<u) (hnu : u<c*q^n) :
      {x∈K | |f x|≤u}⊆A n := by
    induction n with
    | zero => exact fun x hx=>hK hx.1
    | succ n ih =>
      have hDecrease : c*q^(n+1)≤c*q^n := by
        rw [pow_succ,←mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hq1.le
      have hu' := hnu.trans_le hDecrease
      intro x hx
      rw [hNext]
      refine ⟨ih hu' hx,fun H=>?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp H
      obtain ⟨hjJ,hjG⟩ := mem_iUnion.mp hj
      exact (not_le_of_gt hu') ((hLarge n j hjJ x hjG).trans hx.2)
  intro n u hu hnu
  exact (measureReal_mono (hRetain n u hu hnu)).trans (geometric_iteration (sub_nonneg.mpr hp1.le) (M:=fun n=>μ.real (A n)) h0 hStep n)

variable {I : ℕ→Type*}

theorem nested_bound_at_scale (μ : Measure X) [IsFiniteMeasure μ]
    (f : X→ℝ) (J : ∀ n,Finset (I n)) (C G : ∀ n,I n→Set X)
    {c q p B : ℝ} (hq0 : 0<q) (hq1 : q<1) (hp1 : p<1) (hc : 0<c)
    (hMass0 : μ.real Set.univ≤B)
    (hCover : ∀ n x,∃ j∈J n,x∈C n j)
    (hDisj : ∀ n,Set.PairwiseDisjoint (J n:Set (I n)) (C n))
    (hC : ∀ n j,j∈J n → MeasurableSet (C n j))
    (hG : ∀ n j,j∈J n → MeasurableSet (G n j))
    (hSub : ∀ n j,j∈J n → G n j⊆C n j)
    (hMass : ∀ n j,j∈J n → p*μ.real (C n j)≤μ.real (G n j))
    (hLarge : ∀ n j,j∈J n → ∀ x∈G n j,c*q^n≤|f x|)
    (hRefine : ∀ n i,i∈J (n+1) → ∀ x∈C (n+1) i,∀ y∈C (n+1) i,
      ∀ j∈J n,(x∈C n j ↔ y∈C n j) ∧ (x∈G n j ↔ y∈G n j)) :
    ∀ n u,0<u → u<c*q^n → μ.real {x | |f x|≤u}≤B*(1-p)^n := by
  classical
  let R := retainedKeys J C G
  have hR (n : ℕ) (j : I n) (hj : j∈R n) : j∈J n := (Finset.mem_filter.mp hj).1
  have H := partition_bound_at_scale μ f Set.univ (retained J G) R C G
    hq0 hq1 hp1 hc hMass0 (by rw [retained])
    (retained_as_actual_cells J C G hCover hRefine)
    (fun n i hi j hj hij=>hDisj n (hR n i hi) (hR n j hj) hij)
    (fun n j hj=>hC n j (hR n j hj)) (fun n j hj=>hG n j (hR n j hj))
    (fun n j hj=>hSub n j (hR n j hj)) (fun n j hj=>hMass n j (hR n j hj))
    (retained_succ_actual J C G hSub) (fun n j hj=>hLarge n j (hR n j hj))
  simpa only [Set.mem_univ,true_and] using H

end Geometric

variable {I : Type*} [Fintype I] {m : ℕ} [NeZero m]

theorem stopped_calendar_bound_at_scale
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (dur : I→Fin m→ℝ) {a b : ℝ} (ha : 0<a) (hA : ∀ i j,a≤dur i j)
    (hb : 0<b) (hB : ∀ i j,dur i j≤b)
    {t D : ℝ} (ht : 0≤t) (hD : 0<D) (L : ℕ) (hGap : b+(L:ℝ)*b≤D)
    (K : ℕ→I→ℕ) (hK : ∀ n i,timeAt t D n≤((K n i):ℝ)*a)
    {M : ℕ} (hM : 0<M) (F : (I→ℕ→Fin m)→ℝ) {k : ℝ} (hk : 0<k)
    {p : ℝ≥0∞}
    (hLocal : ∀ n (w : JointKey m (K n)),w∈jointGoodKeys dur ha hA (timeAt t D n) (K n) →
      ∃ G : Finset (I→Fin L→Fin m),
        p≤(Measure.pi (fun i=>law (μ i))) (⋃ w∈G,jointCell w) ∧
        ∀ x∈jointStopCell w,
          jointKeyTail w x∈⋃ v∈G,jointCell v →
            k*Real.exp (-(M:ℝ)*timeAt t D n)≤|F x|) :
    ∀ n u,0<u → u<k*Real.exp (-(M:ℝ)*t)*Real.exp (-(M:ℝ)*D)^n →
      (Measure.pi (fun i=>law (μ i))).real {x | |F x|≤u}≤
        (1-(min p (ENNReal.ofReal (1/2))).toReal)^n := by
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
  have hpFin : p0≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  let r := p0.toReal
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
  have H := nested_bound_at_scale P F J Cells G
    hq0 hq1 hr1 hc (show P.real Set.univ≤1 by rw [probReal_univ]) hCover hPart
    (fun n w _=>hC n w) (fun n w _=>hG n w) (fun _ _ _=>inter_subset_left) hLoss
    (fun n w hw x hx=>by rw [he]; exact large n w hw x hx) hRefine
  simpa only [one_mul] using H

end MultiplicativeConvolutions.UniformStoppedCalendarSmallMass
