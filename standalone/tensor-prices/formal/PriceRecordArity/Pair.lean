module

public import PriceRecordArity.Comparison

/-! Freeze all but two different words. The one-word terms on the
frozen coordinates are kept, including their constant offsets. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {L : J → I → K} {f : Phase I X} {g : Phase I Y}

variable {P : R → (X ≃ₗ[K] Y)} {b : I → Y} {i j : R}

theorem sum_axis {D E : Type*} [AddCommGroup D] [AddCommGroup E]
    (p : R → D →+ E) (i : R) (x : D) :
    ∑ r, p r ((Pi.single i x : R → D) r) = p i x := by
  rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same]
  intro r _ h
  rw [Pi.single_eq_of_ne h,map_zero]

theorem Corrects.pair (h : Corrects L f g P b) (hij : i ≠ j) :
    Correction L (record f g (P i).toLinearMap (P j).toLinearMap b) := by
  obtain ⟨a,t,he⟩ := h
  refine ⟨fun x => ∑ r, a r ((Pi.single i x : R → I → X) r),
    fun y => ∑ r, (a r ((Pi.single j y : R → I → X) r) - a r 0),
    fun l u v => t l (Pi.single i u + Pi.single j v),fun x y => ?_⟩
  let w : R → I → X := Pi.single i x + Pi.single j y
  have hs : ∑ r, w r = x+y := by
    have hx := sum_axis (fun _ => AddMonoidHom.id (I → X)) i x
    have hy := sum_axis (fun _ => AddMonoidHom.id (I → X)) j y
    unfold w
    simp only [Pi.add_apply,sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  have hp : ∑ r, P r ∘ w r = P i ∘ x + P j ∘ y := by
    let m (r : R) : (I → X) →+ (I → Y) :=
      AddMonoidHom.mk' (fun z => P r ∘ z) (fun z u => funext fun l => map_add _ _ _)
    change ∑ r, m r (w r) = _
    simp only [w,Pi.add_apply,map_add,sum_add_distrib,sum_axis]
    rfl
  have ha (r : R) : a r (w r) =
      a r ((Pi.single i x : R → I → X) r) + (a r ((Pi.single j y : R → I → X) r) - a r 0) := by
    by_cases hr : r = i
    · subst r
      simp [w,Pi.single_eq_of_ne hij]
    simp [w,Pi.single_eq_of_ne hr]
  have ht (l : J) : observations L w l =
      Pi.single i (Parity.read L l x) + Pi.single j (Parity.read L l y) := by
    rw [← observe_axis,← observe_axis]
    exact funext fun r => map_add _ _ _
  have e := he w
  rw [hs,hp] at e
  simp only [ha,ht,sum_add_distrib] at e
  exact e

variable [Nonempty J]

theorem Corrects.compare (h : Corrects L f g P b) (hij : i ≠ j) :
    Independent L f (translate g b) (P i).toLinearMap (P j).toLinearMap :=
  correction_iff_independent.mp (h.pair hij)

end PhasePrices.RecordArity
