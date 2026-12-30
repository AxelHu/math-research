module
public import PriceTriangle.Lines
public import PriceTriangle.Prime

/-!
# The rank increment for planar cuts

A line splitting the vertices charges the rank of the coefficients
unseen at its singleton vertex. The opposite side knows both inputs.
A line missing the triangle charges the full coefficient pairs on its
empty side. The latter terms vanish for readings in the closed triangle.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle.Projection
open MeasureTheory Finset Module

variable {Θ I K V : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  [Fintype I] [Field K] [AddCommGroup V] [Module K V]
  (A B C : Projection μ) (S : I → Projection μ)

/-- An exterior cut puts the site on the opposite side from all vertices. -/
def exterior (a b c s : Θ → ℝ) : Set (Θ × ℝ) :=
  isolated s (a ⊓ (b ⊓ c)) (a ⊔ (b ⊔ c)) s

/-- The four classes have integrable rank, even for unbounded reading sites. -/
def exteriorEvents : Events I (Θ × ℝ) (μ.prod volume) where
  hit i := exterior A.val B.val C.val (S i).val
  measurable i := isolated_measurable (S i).measurable
    (A.measurable.inf (B.measurable.inf C.measurable))
    (A.measurable.sup (B.measurable.sup C.measurable)) (S i).measurable
  finite i := by
    unfold exterior
    rw [isolated_mass (S i).measurable
      (A.measurable.inf (B.measurable.inf C.measurable))
      (A.measurable.sup (B.measurable.sup C.measurable)) (S i).measurable
      (S i).integrable (A.integrable.inf (B.integrable.inf C.integrable))
      (A.integrable.sup (B.integrable.sup C.integrable)) (S i).integrable]
    exact ENNReal.ofReal_ne_top

/-- Total contribution in rank units from lines isolating the first vertex. -/
def singletonCost (K : Type*) [Field K] [Module K V] (v : I → V) : ℝ :=
  ∫ x, (Set.finrank K (v '' ↑(active (A.events B C S).hit x)) : ℝ) ∂μ.prod volume

/-- Total contribution in rank units from lines missing the triangle. -/
def exteriorCost (K : Type*) [Field K] [Module K V] (v : I → V) : ℝ :=
  ∫ x, (Set.finrank K (v '' ↑(active (A.exteriorEvents B C S).hit x)) : ℝ) ∂μ.prod volume

/-- The sum of integrated ranks for all four classes of lines. -/
def cutPrice (a b : I → Dual K V) : ℝ :=
  A.singletonCost B C S K b + B.singletonCost C A S K a +
  C.singletonCost A B S K (a-b) +
  A.exteriorCost B C S K (fun i => (a i,b i))

theorem exterior_nonneg (K : Type*) [Field K] [Module K V] (v : I → V) :
    0 ≤ A.exteriorCost B C S K v :=
  integral_nonneg fun _ => Nat.cast_nonneg _

theorem exterior_inside {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u+v+w=1) :
    exterior A.val B.val C.val (A.affine B C u v w).val = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨θ,t⟩ h
  have hbounds := convex_bounds (a := A.val θ) (b := B.val θ) (c := C.val θ) hu hv hw hs
  obtain ⟨hl,hh⟩ := hbounds
  rcases h with ⟨_,h₁,h₂⟩ | ⟨_,h₁,h₂⟩
  · exact (lt_trans h₁ h₂).not_ge
      ((min_le_left _ _).trans (hl.trans (le_max_left _ _)))
  exact (lt_trans h₁ h₂).not_ge ((min_le_left _ _).trans (hh.trans (le_max_right _ _)))

theorem exterior_zero (K : Type*) [Field K] [Module K V] (d : I → V)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1) :
    A.exteriorCost B C (fun _ => A.affine B C u v w) K d = 0 := by
  unfold exteriorCost exteriorEvents
  have he (x : Θ × ℝ) : active (fun _ : I => (∅ : Set (Θ × ℝ))) x = ∅ := by
    ext
    simp [mem_active]
  simp only [exterior_inside A B C hu hv hw hs,he,coe_empty,Set.image_empty,Set.finrank_empty,
    Nat.cast_zero,integral_zero]

/-- The integral rank at one common site is its exposure times one rank. -/
theorem single_site (Z : Projection μ) (K : Type*) [Field K] [Module K V] (d : I → V) :
    A.singletonCost B C (fun _ => Z) K d =
      lines μ A.val B.val C.val Z.val * (Set.finrank K (Set.range d) : ℝ) := by
  let T := isolated A.val B.val C.val Z.val
  have hm := isolated_measurable A.measurable B.measurable C.measurable Z.measurable
  have he (x : Θ × ℝ) :
      (Set.finrank K (d '' ↑(active (A.events B C (fun _ : I => Z)).hit x)) : ℝ) =
        T.indicator (fun _ => (Set.finrank K (Set.range d) : ℝ)) x := by
    by_cases h : x ∈ T
    · have hu : active (A.events B C (fun _ : I => Z)).hit x = univ := by
        ext i
        exact (mem_active _ _ _).trans (iff_of_true h (mem_univ _))
      rw [hu,coe_univ,Set.image_univ,Set.indicator_of_mem h]
    have hf : active (A.events B C (fun _ : I => Z)).hit x = ∅ := by
      ext i
      exact (mem_active _ _ _).trans (iff_of_false h (notMem_empty _))
    rw [hf,coe_empty,Set.image_empty,Set.finrank_empty,Set.indicator_of_notMem h,Nat.cast_zero]
  unfold singletonCost
  simp_rw [he]
  rw [integral_indicator_const _ hm,measureReal_def,
    isolated_mass A.measurable B.measurable C.measurable Z.measurable
      A.integrable B.integrable C.integrable Z.integrable,
    ENNReal.toReal_ofReal (lines_nonneg _ _ _ _ _)]
  rfl

end PhasePrices.Triangle.Projection
