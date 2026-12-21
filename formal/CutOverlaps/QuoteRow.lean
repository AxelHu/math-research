import CutOverlaps.Quote

/-! A single row costs at most its forecast budget. The
previous multiplier is constant over each conditioning row. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Cells Ω} {M : ℝ} {f g : Ω → ℝ}

theorem Quote.row (h : Quote μ X Y M f) (x : Ω) :
    (∫ y in Y.atPoint x, payoff μ X Y f y ∂μ) ≤ μ.real (Y.atPoint x) * M := by
  obtain ⟨q,nn,price,good⟩ := h.priced x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price measureReal_nonneg)
  rw [X.integral_sum μ (Y.meas x) (h.known.integrable μ),Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  have m := (Y.meas x).inter (X.part_meas hU)
  rcases (Y.atPoint x ∩ U).eq_empty_or_nonempty with e | ⟨y,hy⟩
  · rw [e,setIntegral_empty]
    exact mul_nonneg measureReal_nonneg (nn U)
  have eq : (Y.pair X).atPoint y = Y.atPoint x ∩ U := by
    simp only [pair,Y.stable hy.1,X.eq_of_mem hU hy.2]
  have constant : EqOn (payoff μ X Y f) (fun _ => payoff μ X Y f y) (Y.atPoint x ∩ U) :=
    fun z hz => h.known y z (eq.symm ▸ hz)
  rw [setIntegral_congr_fun m constant,setIntegral_const,smul_eq_mul,←eq]
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real ((Y.pair X).atPoint y)) with e | pos
  · rw [←e,zero_mul]
    exact mul_nonneg measureReal_nonneg (nn U)
  rw [positive_payment pos,Y.stable hy.1]
  have le := good y hy.1 pos
  rw [X.eq_of_mem hU hy.2] at le
  exact mul_le_mul_of_nonneg_left le measureReal_nonneg

theorem Quote.weighted (h : Quote μ X Y M f) (seen : Y.Known g) (nn : ∀ x, 0 ≤ g x) :
    (∫ x, g x * payoff μ X Y f x ∂μ) ≤ (∫ x, g x ∂μ) * M := by
  have it := ((seen.mono (Y.fst X)).mul h.known).integrable μ
  rw [←setIntegral_univ (f := fun x => g x * payoff μ X Y f x),
    ←setIntegral_univ (f := g),Y.integral_sum μ MeasurableSet.univ it,
    Y.integral_sum μ MeasurableSet.univ (seen.integrable μ),Finset.sum_mul]
  refine Finset.sum_le_sum fun U hU => ?_
  obtain ⟨x,rfl⟩ := Y.represented hU
  have eq : EqOn (fun y => g y * payoff μ X Y f y) (fun y => g x * payoff μ X Y f y)
      (Y.atPoint x) := fun y hy => congrArg (· * payoff μ X Y f y) (seen x y hy)
  have fixed : EqOn g (fun _ => g x) (Y.atPoint x) := fun y hy => seen x y hy
  rw [univ_inter,setIntegral_congr_fun (Y.meas x) eq,integral_const_mul,
    setIntegral_congr_fun (Y.meas x) fixed,setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (h.row x) (nn x)).trans_eq (by ring)

end CutOverlaps.Cells
