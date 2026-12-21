import CutOverlaps.CellInfo

/-! Entropy on a measurable node. Splitting a node by a flag
localizes the two costs to the two children, even if one has
zero mass. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {A B D : Set Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]

theorem cut_mass (mD : MeasurableSet D) (mA : MeasurableSet A) :
    μ.real (D ∩ A) + μ.real (D ∩ Aᶜ) = μ.real D := by
  have dis : Disjoint (D ∩ A) (D ∩ Aᶜ) := disjoint_left.mpr fun _ x y => y.2 x.2
  rw [←measureReal_union dis (mD.inter mA.compl),←inter_union_distrib_left,
    union_compl_self,inter_univ]

omit [IsFiniteMeasure μ] in
theorem cut_integral (mD : MeasurableSet D) (mA : MeasurableSet A)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ x in D, f x ∂μ) = (∫ x in D ∩ A, f x ∂μ) + (∫ x in D ∩ Aᶜ, f x ∂μ) := by
  have dis : Disjoint (D ∩ A) (D ∩ Aᶜ) := disjoint_left.mpr fun _ x y => y.2 x.2
  rw [←setIntegral_union dis (mD.inter mA.compl) hf.integrableOn hf.integrableOn,
    ←inter_union_distrib_left,union_compl_self,inter_univ]

theorem flag_on (mD : MeasurableSet D) (mA : MeasurableSet A) (X Y : Cells Ω) :
    entropy μ D X (Y.pair (flag A mA)) =
      entropy μ (D ∩ A) X Y + entropy μ (D ∩ Aᶜ) X Y := by
  unfold entropy
  rw [cut_integral μ mD mA (score_integrable μ _ _ _)]
  congr 1
  · refine setIntegral_congr_fun (mD.inter mA) fun x hx => ?_
    simp only [score,pointCost,pair,flag,hx.2,if_true,inter_assoc,inter_left_comm,
      inter_comm]
  · refine setIntegral_congr_fun (mD.inter mA.compl) fun x hx => ?_
    have h : x ∉ A := hx.2
    simp only [score,pointCost,pair,flag,h,if_false,inter_assoc,inter_left_comm,
      inter_comm]

theorem flag_row (mB : MeasurableSet B) (mA : MeasurableSet A) (D : Set Ω) :
    (∫ x in B, score μ D (flag A mA) (blank Ω) x ∂μ) =
      μ.real (B ∩ A) * (bits (μ.real (D ∩ A)) - bits (μ.real D)) +
      μ.real (B ∩ Aᶜ) * (bits (μ.real (D ∩ Aᶜ)) - bits (μ.real D)) := by
  rw [cut_integral μ mB mA (score_integrable μ _ _ _)]
  congr 1
  · have eq : EqOn (score μ D (flag A mA) (blank Ω))
        (fun _ => bits (μ.real (D ∩ A)) - bits (μ.real D)) (B ∩ A) := by
      intro x hx
      simp only [score,pointCost,pair,flag,hx.2,if_true,blank_at,univ_inter,inter_univ]
    rw [setIntegral_congr_fun (mB.inter mA) eq,setIntegral_const,smul_eq_mul]
  · have eq : EqOn (score μ D (flag A mA) (blank Ω))
        (fun _ => bits (μ.real (D ∩ Aᶜ)) - bits (μ.real D)) (B ∩ Aᶜ) := by
      intro x hx
      have h : x ∉ A := hx.2
      simp only [score,pointCost,pair,flag,h,if_false,blank_at,univ_inter,inter_univ]
    rw [setIntegral_congr_fun (mB.inter mA.compl) eq,setIntegral_const,smul_eq_mul]

end CutOverlaps.Cells
