import ProductFibres.FirstCrossing

/-! The bounded set needed for cylinder diameters follows from the
probability equations. No moment condition is imposed. -/
noncomputable section
namespace ProductFibres.Stop
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {I : Type*} [Fintype I]

theorem bounded_law (p : I → ℝ≥0∞) (f : I → X → X) (hf : ∀ i, Measurable (f i))
    (hm : μ = ∑ i, p i • μ.map (f i))
    {B R : ℝ} (hR : 0 ≤ R) (hR' : R < 1)
    (h : ∀ i x, ‖f i x‖ ≤ B + R * ‖x‖) :
    ∃ M : ℝ, ∀ᵐ x ∂μ, x ∈ closedBall (0:X) M := by
  have hp : ∑ i, p i = 1 := by
    have e := congrArg (fun ν : Measure X => ν univ) hm
    have hu (i : I) : μ.map (f i) univ = 1 := by
      rw [Measure.map_apply (hf i) MeasurableSet.univ,preimage_univ,measure_univ]
    simpa only [measure_univ,Measure.finset_sum_apply,Measure.smul_apply,hu,
      smul_eq_mul,mul_one] using e.symm
  let M := (B+1)/(1-R)
  have hM : M*(1-R) = B+1 := div_mul_cancel₀ _ (sub_pos.mpr hR').ne'
  let S (n : ℕ) := {x : X | M+n < ‖x‖}
  have hs (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hx (n : ℕ) (i : I) : f i ⁻¹' S n ⊆ S (n+1) := by
    intro x ex
    change M+(n:ℝ) < ‖f i x‖ at ex
    change M+((n+1:ℕ):ℝ) < ‖x‖
    push_cast
    by_contra! e
    have hw := mul_le_mul_of_nonneg_left e hR
    have hn := mul_le_mul_of_nonneg_right hR'.le (by positivity : (0:ℝ) ≤ n+1)
    linarith only [hw,hn,hM,ex,h i x]
  have hstep (n : ℕ) : μ (S n) ≤ μ (S (n+1)) := by
    calc
      _ = ∑ i, p i * μ (f i ⁻¹' S n) := by
        calc
          _ = (∑ i, p i • μ.map (f i)) (S n) := congrArg (fun ν : Measure X => ν (S n)) hm
          _ = _ := by
            rw [Measure.finset_sum_apply]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Measure.smul_apply,Measure.map_apply (hf i) (hs n),smul_eq_mul]
      _ ≤ ∑ i, p i * μ (S (n+1)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (measure_mono (hx n i)) _
      _ = _ := by rw [← Finset.sum_mul,hp,one_mul]
  have hanti : Antitone S := by
    intro m n he x hx'
    exact lt_of_le_of_lt (add_le_add_right (Nat.cast_le.mpr he) M) hx'
  have he : (⋂ n, S n) = ∅ := by
    ext x
    simp only [mem_iInter,mem_empty_iff_false,iff_false]
    obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖ - M)
    intro hx'
    exact (show ¬ M+(n:ℝ) < ‖x‖ by linarith) (hx' n)
  have hl := tendsto_measure_iInter_atTop (μ:=μ) (fun n => (hs n).nullMeasurableSet)
    hanti ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at hl
  have hz : μ (S 0) ≤ 0 := ge_of_tendsto hl (Eventually.of_forall
    fun n => monotone_nat_of_le_succ (f:=fun n => μ (S n)) hstep (Nat.zero_le n))
  refine ⟨M,mem_ae_iff.mpr ?_⟩
  have he' : (closedBall (0:X) M)ᶜ = S 0 := by
    ext x
    simp [S]
  exact he' ▸ nonpos_iff_eq_zero.mp hz

end ProductFibres.Stop
