import CutOverlaps.WordCost

/-! Finite measurable partitions written as their cells through
each point. This representation allows the label spaces at two
successive steps to be unrelated. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps

structure Cells (X : Type*) [MeasurableSpace X] where
  atPoint : X → Set X
  mem : ∀ x, x ∈ atPoint x
  stable : ∀ ⦃x y⦄, y ∈ atPoint x → atPoint y = atPoint x
  meas : ∀ x, MeasurableSet (atPoint x)
  finite : (range atPoint).Finite

namespace Cells

variable {X Y : Type*} [MeasurableSpace X]

def byLabel (f : X → Y) (hm : ∀ y, MeasurableSet {x | f x = y})
    (hf : (range f).Finite) : Cells X where
  atPoint x := {y | f y = f x}
  mem _ := rfl
  stable := by
    intro x y h
    rw [show f y = f x from h]
  meas x := hm (f x)
  finite := (hf.image (fun z => {x | f x = z})).subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨f x,mem_range_self x,rfl⟩)

def pair (P Q : Cells X) : Cells X where
  atPoint x := P.atPoint x ∩ Q.atPoint x
  mem x := ⟨P.mem x,Q.mem x⟩
  stable := fun _ _ h => by rw [P.stable h.1,Q.stable h.2]
  meas x := (P.meas x).inter (Q.meas x)
  finite := (P.finite.image2 (fun a b => a ∩ b) Q.finite).subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,mem_range_self x,_,mem_range_self x,rfl⟩)

def flag (B : Set X) (hB : MeasurableSet B) : Cells X where
  atPoint x := if x ∈ B then B else Bᶜ
  mem x := by by_cases hx : x ∈ B <;> simp [hx]
  stable := by
    intro x y h
    by_cases hx : x ∈ B
    · have hy : y ∈ B := by simpa [hx] using h
      simp [hx,hy]
    · have hy : y ∉ B := by simpa [hx] using h
      simp [hx,hy]
  meas x := by split <;> [exact hB;exact hB.compl]
  finite := (show ({B,Bᶜ} : Set (Set X)).Finite by simp).subset (by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ B <;> simp [hx])

def refines (P Q : Cells X) := ∀ x, P.atPoint x ⊆ Q.atPoint x

theorem refines.pair {P Q R : Cells X} (h : P.refines Q) (g : P.refines R) :
    P.refines (Q.pair R) := fun x => subset_inter (h x) (g x)

theorem refines.trans {P Q R : Cells X} (h : P.refines Q) (g : Q.refines R) :
    P.refines R := fun x => (h x).trans (g x)

theorem fst (P Q : Cells X) : (P.pair Q).refines P := fun _ => inter_subset_left

theorem snd (P Q : Cells X) : (P.pair Q).refines Q := fun _ => inter_subset_right

variable (P : Cells X)

def parts := P.finite.toFinset

theorem represented {U : Set X} (h : U ∈ P.parts) : ∃ x, P.atPoint x = U :=
  P.finite.mem_toFinset.mp h

theorem part_meas {U : Set X} (h : U ∈ P.parts) : MeasurableSet U := by
  obtain ⟨x,rfl⟩ := P.represented h
  exact P.meas x

theorem eq_of_mem {U : Set X} (h : U ∈ P.parts) {x : X} (hx : x ∈ U) :
    P.atPoint x = U := by
  obtain ⟨y,rfl⟩ := P.represented h
  exact P.stable hx

theorem cover (D : Set X) : (⋃ U ∈ P.parts, D ∩ U) = D := by
  ext x
  exact ⟨fun h => by
    obtain ⟨_,_,a⟩ := mem_iUnion₂.mp h
    exact a.1, fun h => mem_iUnion₂.mpr
      ⟨P.atPoint x,P.finite.mem_toFinset.mpr (mem_range_self x),h,P.mem x⟩⟩

theorem disjoint (D : Set X) : PairwiseDisjoint (↑P.parts : Set (Set X)) (fun U => D ∩ U) := by
  intro U hU V hV ne
  exact disjoint_left.mpr fun _ hu hv =>
    ne ((P.eq_of_mem hU hu.2).symm.trans (P.eq_of_mem hV hv.2))

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem mass_sum {D : Set X} (hD : MeasurableSet D) :
    ∑ U ∈ P.parts, μ.real (D ∩ U) = μ.real D := by
  rw [←measureReal_biUnion_finset (P.disjoint D)
    (fun _ h => hD.inter (P.part_meas h)),P.cover]

omit [IsFiniteMeasure μ] in
theorem integral_sum {D : Set X} (hD : MeasurableSet D)
    {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x in D, f x ∂μ) = ∑ U ∈ P.parts, ∫ x in D ∩ U, f x ∂μ := by
  rw [←integral_biUnion_finset _ (fun _ h => hD.inter (P.part_meas h)) (P.disjoint D)
    (fun _ _ => hf.integrableOn),P.cover]

theorem integrable (f : Set X → ℝ) : Integrable (fun x => f (P.atPoint x)) μ := by
  have cover : (⋃ U ∈ P.parts, U) = univ := by simpa using P.cover univ
  have h : IntegrableOn (fun x => f (P.atPoint x)) (⋃ U ∈ P.parts, U) μ := by
    refine (integrableOn_finset_iUnion).mpr fun U hU => ?_
    have e : EqOn (fun x => f (P.atPoint x)) (fun _ => f U) U := fun _ hx =>
      congrArg f (P.eq_of_mem hU hx)
    exact (integrableOn_congr_fun e (P.part_meas hU)).mpr (integrable_const _)
  rwa [cover,integrableOn_univ] at h

end Cells
end CutOverlaps
