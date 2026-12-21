import CutOverlaps.RealDimension

/-! Even if the given integer-precision reports are arbitrary
measurable readings, canonical products suffice for all positive
real exponents. The error sequence may depend on the exponent. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} {p : Process A} {S a : ℝ}

theorem ExpReports.precision (reports : ExpReports f p S) (positive : 0 < a) :
    ∃ (P : ℕ → Cells (Path A)) (err : ℕ → ℝ), Tendsto err atTop (𝓝 0) ∧
      (∀ n, (words A n).refines (P n) ∧ (productLabel f n).refines (P n) ∧
        Accurate f n (P n) (tolerance ((2:ℝ)^(a*(n:ℝ))))) ∧
      ∀ n : ℕ, 0 < n → entropyOf p (P n) ≤ (S+err n) * (n:ℝ) := by
  obtain ⟨b,hb⟩ := exists_nat_gt a
  have pos : 0 < b := Nat.cast_pos.mp (positive.trans hb)
  let P := First.target f b
  let v := fun n => entropyOf p (P n)
  obtain ⟨err,limit,high⟩ := reports.level_zero pos
  refine ⟨P,First.excess v S,?_,?_,fun n hn => First.excess_bound v S hn⟩
  · have top : Tendsto (fun n => max 0 (err n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (0:ℝ))).max limit
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    · exact Eventually.of_forall fun _ => le_max_left _ _
    filter_upwards [high,eventually_gt_atTop 0] with n price hn
    rw [reading,scale,width,pow_zero,mul_one] at price
    have pay : v n / (n:ℝ) ≤ S + err n :=
      (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr price
    exact max_le_max le_rfl (by linarith only [pay])
  intro n
  have prod := First.target_product f b n
  have word : (words A n).refines (productLabel f n) :=
    fun _ _ u => (product_eq _ _ _ _).mpr (multiply_depends _ _ u)
  refine ⟨word.trans prod,prod,?_⟩
  intro x y same
  refine (First.target_accurate f b n x y same).trans (tolerance_anti ?_)
  rw [magnitude,←Real.rpow_natCast,Nat.cast_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _))

end CutOverlaps.Components
