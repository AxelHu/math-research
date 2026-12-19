import ProductFibres.LayerAllocation
import ProductFibres.CommonMass

/-! A bound for a whole family of windows survives one stopped decomposition.
Only the first occupied observation needs a diameter estimate in this step. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Filter Metric Set Blocks
open scoped ENNReal

variable {I : Type*} [Fintype I] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Y : I → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]

def window (P : ∀ i, E →L[ℝ] Y i) (y : ∀ i, Y i) (r : I → ℝ) : Set E :=
  {x | ∀ i, P i x ∈ closedBall (y i) (r i)}

def reframe (P : ∀ i, E →L[ℝ] Y i) (C : Frame E) : ∀ i, E →L[ℝ] Y i :=
  fun i => (P i).comp C.val

/-- Entries with no assigned slots are free, so a constraint on that entry
can be dropped even if its radius is very large. -/
def caps (ξ : Measure E) (P : ∀ i, E →L[ℝ] Y i) (u : I → ℝ) (m : ℕ) (B t : ℝ) : Prop :=
  ∀ order n : I → ℕ, (∑ i, n i) ≤ m → ∀ (y : ∀ i, Y i) (r : I → ℝ),
    (∀ i, 0 < n i → r i ≤ t^(slots order n i)) →
      ξ (window P y r) ≤ ENNReal.ofReal (B*t^(spent n u))

variable {μ ξ : Measure E} [IsProbabilityMeasure μ] {P : ∀ i, E →L[ℝ] Y i}
  {u : I → ℝ} {m : ℕ} {B t : ℝ}

omit [BorelSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem zero_cap (hξ : ξ ≤ μ) (hB : 1 ≤ B)
    {n : I → ℕ} (hn : (∑ i, n i) ≤ 0) (W : Set E) :
    ξ W ≤ ENNReal.ofReal (B*t^(spent n u)) := by
  have hz : ∀ i, n i = 0 := fun i => Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hn)
  have hr : 1 ≤ ENNReal.ofReal B := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hB
  simpa [spent,hz] using (hξ W).trans ((prob_le_one (μ:=μ) (s:=W)).trans hr)

theorem tail_window (C : Frame E) (z : E) (ht : 0 < t)
    (hc : caps ξ (reframe P C) u m B t)
    (order n : I → ℕ) (hn : (∑ i, n i) ≤ m) (y : ∀ i, Y i) (r : I → ℝ)
    (hr : ∀ i, 0 < n i → r i ≤ t^(slots order n i + 1)) :
    ξ.map (fun x => z + t • C.val x) (window P y r) ≤
      ENNReal.ofReal (B*t^(spent n u)) := by
  have hm : Measurable (fun x => z + t • C.val x) :=
    (continuous_const.add (continuous_const.smul C.val.continuous)).measurable
  have hw : MeasurableSet (window P y r) := by
    rw [window,setOf_forall]
    exact MeasurableSet.iInter fun i => (P i).continuous.measurable measurableSet_closedBall
  rw [Measure.map_apply hm hw]
  let w : ∀ i, Y i := fun i => t⁻¹ • (y i - P i z)
  refine le_trans (measure_mono ?_) (hc order n hn w (fun i => r i/t) ?_)
  · intro x hx i
    have he : dist (P i (z + t • C.val x)) (y i) =
        t * dist (reframe P C i x) (w i) := by
      calc
        _ = dist (P i z + t • reframe P C i x) (P i z + t • w i) := by
          simp only [w,smul_inv_smul₀ ht.ne',add_sub_cancel,map_add,map_smul,reframe,
            ContinuousLinearMap.comp_apply]
        _ = _ := by rw [dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
    exact mem_closedBall.mpr ((le_div_iff₀ ht).mpr
      (by rw [mul_comm,← he]; exact mem_closedBall.mp (hx i)))
  · intro i hi
    rw [div_le_iff₀ ht,← pow_succ]
    exact hr i hi

/-- Apply a single coarse restriction and one tail restriction per cylinder.
The same output covers all orderings and integer budgets up to the new depth. -/
theorem extend_caps {K : Set E} (hK : ∀ᵐ x ∂μ, x ∈ K)
    {l : ℕ} (p : Fin l → ℝ≥0∞) (z : Fin l → E) (C : Fin l → Frame E)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hμ : μ = ∑ j, p j • μ.map (fun x => z j + t • (C j).val x))
    {d : ℝ} (hd : ∀ i j, ∀ x ∈ K, ∀ y ∈ K,
      dist (P i (z j + t • (C j).val x)) (P i (z j + t • (C j).val y)) ≤ d*t)
    {A : ℝ} (hA : 0 < A) {a b : ℝ≥0∞}
    (hcoarse : ∃ α : Measure E, α ≤ μ ∧ a ≤ α univ ∧
      ∀ i y, α (P i ⁻¹' closedBall y (d*t+t)) ≤ ENNReal.ofReal (A*t^(u i)))
    (htail : ∀ j, ∃ τ : Measure E, τ ≤ μ ∧ b ≤ τ univ ∧
      caps τ (reframe P (C j)) u m B t) :
    ∃ ξ : Measure E, ξ ≤ μ ∧ a*b ≤ ξ univ ∧ caps ξ P u (m+1) (max 1 (A*B)) t := by
  obtain ⟨α,hα,ha,hcut⟩ := hcoarse
  choose τ hτ hb hc using htail
  let f (j : Fin l) (x : E) := z j + t • (C j).val x
  have hf (j : Fin l) : Measurable (f j) :=
    (continuous_const.add (continuous_const.smul (C j).val.continuous)).measurable
  haveI : ∀ j, IsProbabilityMeasure (μ.map (f j)) :=
    fun j => Measure.isProbabilityMeasure_map (hf j).aemeasurable
  have hq (j : Fin l) : b ≤ (τ j).map (f j) univ := by
    rw [Measure.map_apply (hf j) MeasurableSet.univ,preimage_univ]
    exact hb j
  obtain ⟨ξ,hξ,hmass,hcap⟩ := Splice.reweight p (fun j => μ.map (f j)) hμ hα
    (fun j => (τ j).map (f j)) (fun j => Measure.map_mono (hτ j) (hf j)) hq
  refine ⟨ξ,hξ,(mul_le_mul_left ha _).trans hmass,?_⟩
  intro order n hn y r hr
  by_cases hz : (∑ i, n i) ≤ 0
  · exact zero_cap hξ (le_max_left ..) hz _
  obtain ⟨i,n',hi,hs,hprice,hsub,hslots⟩ := peel order n u (lt_of_not_ge hz)
  have hn' : (∑ j, n' j) ≤ m := by omega
  have hi' : r i ≤ t := by
    refine (hr i hi).trans ?_
    rw [hslots i (Or.inl hi),pow_succ]
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht' (n:=slots order n' i)) ht.le)
  have hrest : ∀ j, 0 < n' j → r j ≤ t^(slots order n' j + 1) := by
    intro j hj
    have hpos : 0 < n j := hj.trans_le (hsub j)
    rw [← hslots j (Or.inr hj)]
    exact hr j hpos
  refine le_trans (hcap (window P y r) (P i ⁻¹' closedBall (y i) (d*t+t))
    (ENNReal.ofReal (B*t^(spent n' u))) ?_ ?_) ?_
  · intro j
    exact tail_window (C j) (z j) ht (hc j) order n' hn' y r hrest
  · intro j
    rcases Splice.cylinder_alternative hK (P i).continuous.measurable (hf j)
        (hd i j) (y i) t with h|h
    · exact Or.inl h
    · refine Or.inr (Measure.absolutelyContinuous_of_le (Measure.map_mono (hτ j) (hf j))
        (measure_mono_null ?_ h))
      exact fun x hx => closedBall_subset_closedBall hi' (hx i)
  · refine le_trans (mul_le_mul_left (hcut i (y i)) _) ?_
    rw [Splice.product_power ht hA,hprice,add_comm (u i)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right ..) (Real.rpow_nonneg ht.le _))

end ProductFibres.Layers
