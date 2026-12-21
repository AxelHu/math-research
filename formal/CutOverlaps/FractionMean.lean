import CutOverlaps.Fraction

/-! Orthogonality of finite conditional fractions. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y Z : Cells Ω} {f : Ω → ℝ} {U E : Set Ω}

theorem coefficient (μ : Measure Ω) [IsFiniteMeasure μ] (Y : Cells Ω)
    (x : Ω) (U : Set Ω) :
    μ.real (Y.atPoint x) * fraction μ Y U x = μ.real (Y.atPoint x ∩ U) := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real (Y.atPoint x)) with eq | pos
  · have h := measureReal_mono (μ := μ) (show Y.atPoint x ∩ U ⊆ Y.atPoint x from inter_subset_left)
    rw [←eq,zero_mul]
    exact le_antisymm measureReal_nonneg (h.trans_eq eq.symm)
  exact mul_div_cancel₀ _ pos.ne'

theorem Known.fraction_mean (h : Y.Known f) (μ : Measure Ω) [IsFiniteMeasure μ]
    (mU : MeasurableSet U) :
    (∫ x, f x * fraction μ Y U x ∂μ) = ∫ x in U, f x ∂μ := by
  have it := (h.mul (fraction_known μ Y U)).integrable μ
  rw [←setIntegral_univ (f := fun x => f x * fraction μ Y U x),
    Y.integral_sum μ MeasurableSet.univ it,Y.integral_sum μ mU (h.integrable μ)]
  refine Finset.sum_congr rfl fun V hV => ?_
  obtain ⟨x,rfl⟩ := Y.represented hV
  have e : EqOn (fun y => f y * fraction μ Y U y) (fun _ => f x * fraction μ Y U x)
      (Y.atPoint x) := fun y hy => h.mul (fraction_known μ Y U) x y hy
  have g : EqOn f (fun _ => f x) (U ∩ Y.atPoint x) := fun y hy => h x y hy.2
  rw [univ_inter,setIntegral_congr_fun (Y.meas x) e,setIntegral_const,smul_eq_mul,
    setIntegral_congr_fun (mU.inter (Y.meas x)) g,setIntegral_const,smul_eq_mul,
    inter_comm U,←coefficient μ Y x U]
  ring

def Event (Y : Cells Ω) (E : Set Ω) := ∀ x ∈ E, Y.atPoint x ⊆ E

theorem Event.measurable (h : Y.Event E) : MeasurableSet E :=
  Angles.cells_measurable Y h

theorem Event.mono (h : Y.Event E) (r : Z.refines Y) : Z.Event E :=
  fun x hx => (r x).trans (h x hx)

theorem Event.known (h : Y.Event E) : Y.Known (bit E) := by
  intro x y hy
  by_cases hx : x ∈ E
  · simp [bit,hx,h x hx hy]
  have ny : y ∉ E := fun hit => hx (h y hit (show x ∈ Y.atPoint y by rw [Y.stable hy]; exact Y.mem x))
  simp [bit,hx,ny]

theorem Known.orthogonal (h : Y.Known f) (r : Z.refines Y) (mU : MeasurableSet U) :
    (∫ x, f x * (fraction μ Z U x - fraction μ Y U x) ∂μ) = 0 := by
  simp_rw [mul_sub]
  rw [integral_sub ((h.mono r).mul (fraction_known μ Z U) |>.integrable μ)
    ((h.mul (fraction_known μ Y U)).integrable μ),
    (h.mono r).fraction_mean μ mU,h.fraction_mean μ mU,sub_self]

end CutOverlaps.Cells
