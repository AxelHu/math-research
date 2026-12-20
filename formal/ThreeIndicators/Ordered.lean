import ThreeIndicators.Regions

/-! Prefix masses show that ordering the three dual weights suffices. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

theorem prefix_squares {x y z a b c A B C : ℝ}
    (h₁ : a ≤ A) (h₂ : a+b ≤ A+B) (h₃ : a+b+c ≤ A+B+C)
    (hp : y^2*b ≤ x^2*a) (hq : z^2*c ≤ y^2*b) (hr : 0 ≤ c) :
    (x*a)^2+(y*b)^2+(z*c)^2 ≤ (x*A)^2+(y*B)^2+(z*C)^2 := by
  have hu := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp)
  have hv := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq)
  have hw := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sq_nonneg z) hr)
  linarith only [hu,hv,hw,sq_nonneg (x*(a-A)),sq_nonneg (y*(b-B)),sq_nonneg (z*(c-C))]

variable {Ω : Type*} [MeasurableSpace Ω] {T U V E F G : Set Ω} {x y z D : ℝ}

structure Allocation (T U V E F G : Set Ω) : Prop where
  e : MeasurableSet E
  f : MeasurableSet F
  g : MeasurableSet G
  et : E ⊆ T
  fu : F ⊆ U
  gv : G ⊆ V
  ef : Disjoint E F
  eg : Disjoint E G
  fg : Disjoint F G

theorem Allocation.rotate (h : Allocation T U V E F G) : Allocation U V T F G E :=
  ⟨h.f,h.g,h.e,h.fu,h.gv,h.et,h.fg,h.ef.symm,h.eg.symm⟩

theorem Allocation.flip (h : Allocation T U V E F G) : Allocation T V U E G F :=
  ⟨h.e,h.g,h.f,h.et,h.gv,h.fu,h.eg,h.ef,h.fg.symm⟩

theorem priority_allocation (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hV : MeasurableSet V) : Allocation T U V T (U \ T) (V \ (T ∪ U)) := by
  refine ⟨hT,hU.diff hT,hV.diff (hT.union hU),Subset.rfl,diff_subset,diff_subset,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr (fun _ ht hu => hu.2 ht)
  · exact Set.disjoint_left.mpr (fun _ ht hv => hv.2 (Or.inl ht))
  · exact Set.disjoint_left.mpr (fun _ hu hv => hv.2 (Or.inr hu.1))

def cost (μ : Measure Ω) (x y z : ℝ) (E F G : Set Ω) : ℝ :=
  (x*μ.real E)^2+(y*μ.real F)^2+(z*μ.real G)^2

def assignments (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) : Set ℝ :=
  {v | ∃ E F G, Allocation T U V E F G ∧ v = cost μ x y z E F G}

theorem cost_rotate (μ : Measure Ω) (x y z : ℝ) (E F G : Set Ω) :
    cost μ x y z E F G = cost μ y z x F G E := by
  unfold cost
  ring

theorem cost_flip (μ : Measure Ω) (x y z : ℝ) (E F G : Set Ω) :
    cost μ x y z E F G = cost μ x z y E G F := by
  unfold cost
  ring

variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem union_prefix (μ : Measure Ω) [IsFiniteMeasure μ] (hT : MeasurableSet T)
    (hU : MeasurableSet U) : μ.real (T ∪ U) = μ.real T + μ.real (U \ T) := by
  have h := measureReal_union_add_inter' (μ := μ) (t := T) hU
  have h' := measureReal_diff_add_inter (μ := μ) (s := U) hT
  rw [union_comm]
  linarith only [h,h']

theorem ordered_cost (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : Allocation T U V E F G) (hp : y^2*μ.real F ≤ x^2*μ.real E)
    (hq : z^2*μ.real G ≤ y^2*μ.real F) :
    cost μ x y z E F G ≤ priorityCost μ x y z T U V := by
  have hu := union_subset_union h.et h.fu
  have h₂ := measureReal_mono (μ := μ) hu
  have h₃ := measureReal_mono (μ := μ) (union_subset_union hu h.gv)
  rw [measureReal_union h.ef h.f,union_prefix μ hT hU] at h₂
  rw [measureReal_union (Set.disjoint_union_left.mpr ⟨h.eg,h.fg⟩) h.g,
    measureReal_union h.ef h.f,union_prefix μ (hT.union hU) hV,union_prefix μ hT hU] at h₃
  exact prefix_squares (measureReal_mono h.et) h₂ h₃ hp hq measureReal_nonneg

end ThreeIndicators
