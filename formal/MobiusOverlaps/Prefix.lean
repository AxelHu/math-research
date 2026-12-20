import MobiusOverlaps.Tail
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Elementary finite-prefix calculus for the adaptive trials.
It allows direct integration over the original process, without
requiring a separately constructed conditional kernel. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts

variable {A Y : Type*} {b c : ℕ}

def Depends (b : ℕ) (f : Path A → Y) :=
  ∀ ⦃x y⦄, block 0 b x = block 0 b y → f x = f y

theorem Depends.longer {f : Path A → Y} (h : Depends b f) (e : b ≤ c) : Depends c f :=
  fun _ _ a => h (shorter_prefix e a)

variable [Nonempty A]

def extend (u : Word A b) : Path A := fun j =>
  if h : 0 ≤ j ∧ j < b then u ⟨j.toNat,by omega⟩ else Classical.arbitrary A

@[simp] theorem read_extend (u : Word A b) : block 0 b (extend u) = u := by
  funext i
  simp [block,extend,i.isLt]

theorem Depends.value {f : Path A → Y} (h : Depends b f) {u : Word A b} {x : Path A}
    (hx : x ∈ cylinder 0 u) : f x = f (extend u) :=
  h (Eq.trans hx (read_extend u).symm)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem Depends.measurable [MeasurableSpace Y] {f : Path A → Y} (h : Depends b f) :
    Measurable f := by
  intro S _
  have e : f ⁻¹' S = prefixEvent (b := b) (fun u => f (extend u) ∈ S) := by
    ext x
    change f x ∈ S ↔ f (extend (block 0 b x)) ∈ S
    rw [h.value (u := block 0 b x) (x := x) rfl]
  rw [e]
  exact prefix_measurable _

theorem Depends.integrable {f : Path A → ℝ} (h : Depends b f) (μ : Measure (Path A))
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun u : Word A b => ‖f (extend u)‖)
  refine Integrable.of_bound h.measurable.aestronglyMeasurable C (ae_of_all _ fun x => ?_)
  rw [h.value (u := block 0 b x) (x := x) rfl]
  exact hC (mem_range_self _)

omit [Nonempty A] in
theorem integrate_prefix (b : ℕ) {μ : Measure (Path A)} {f : Path A → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ u : Word A b, ∫ x in cylinder 0 u, f x ∂μ := by
  have cover : (⋃ u ∈ (Finset.univ : Finset (Word A b)), cylinder 0 u) = univ :=
    eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨block 0 b x,Finset.mem_univ _,rfl⟩
  have disj : PairwiseDisjoint (↑(Finset.univ : Finset (Word A b)) : Set (Word A b))
      (cylinder 0) := by
    intro u _ v _ huv
    exact disjoint_left.mpr fun _ hu hv => huv ((Eq.symm hu).trans hv)
  rw [←integral_biUnion_finset _ (fun i _ => cylinder_measurable 0 i) disj
    (fun _ _ => hf.integrableOn),cover,setIntegral_univ]

end MobiusOverlaps.Cuts
