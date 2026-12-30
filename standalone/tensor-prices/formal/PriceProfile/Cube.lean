module

public import PriceProfile.Circle
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Passing from product Lebesgue measure to iterated interval integrals

The outermost coordinate in a finite product is peeled off by the
measure-preserving equivalence for Fin (n+1). Fubini gives integrable
slices almost everywhere, which suffices for the recursive formula.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Function MeasureTheory

variable {n : ℕ} {c d : ℝ}

/-- The common integration domain of all labeled cut coordinates. -/
def cube (n : ℕ) (c d : ℝ) : Set (Point (Fin n)) :=
  Set.univ.pi fun _ => Set.Ioc c d

theorem cube_measure (n : ℕ) (c d : ℝ) :
    volume.restrict (cube n c d) =
      Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc c d)) := by
  rw [volume_pi,cube,Measure.restrict_pi_pi]

theorem rectangle_cons (c d : ℝ) (L : List (Fin n)) (G : FieldOn (Fin (n+1)))
    (t : ℝ) (x : Point (Fin n)) :
    rectangle (fun _ => c) (fun _ => d) (L.map Fin.succ) G (Fin.cons t x) =
      rectangle (fun _ => c) (fun _ => d) L (fun y => G (Fin.cons t y)) x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons,rectangle,← Fin.cons_update,ih]

theorem rectangle_succ (c d : ℝ) (G : FieldOn (Fin (n+1))) (x : Point (Fin (n+1))) :
    rectangle (fun _ => c) (fun _ => d) (List.finRange (n+1)) G x =
      ∫ t in c..d, rectangle (fun _ => c) (fun _ => d) (List.finRange n)
        (fun y => G (Fin.cons t y)) (Fin.tail x) := by
  have he (t : ℝ) : update x 0 t = Fin.cons t (Fin.tail x) := by
    have hh := Fin.cons_self_tail (update x 0 t)
    rw [update_self,Fin.tail_update_zero] at hh
    exact hh.symm
  rw [List.finRange_succ,rectangle]
  simp only [he,rectangle_cons]

theorem product_integral (hcd : c ≤ d) (G : FieldOn (Fin n)) (base : Point (Fin n))
    (hi : Integrable G (Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc c d)))) :
    (∫ z, G z ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc c d))) =
      rectangle (fun _ => c) (fun _ => d) (List.finRange n) G base := by
  let μ := volume.restrict (Set.Ioc c d)
  induction n with
  | zero =>
    rw [integral_unique,measureReal_def,Measure.pi_univ]
    simp [rectangle]
    exact congrArg G (Subsingleton.elim _ _)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hm : MeasurePreserving e.symm (μ.prod (Measure.pi (fun _ : Fin n => μ)))
        (Measure.pi (fun _ : Fin (n+1) => μ)) :=
      MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ => μ) 0)
    have he (z : ℝ × Point (Fin n)) : e.symm z = Fin.cons z.1 z.2 := by
      unfold e
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply,Fin.insertNth_zero']
    have hg := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
    change Integrable (fun z => G (e.symm z)) _ at hg
    rw [← hm.integral_comp' G,integral_prod _ hg,rectangle_succ,
      intervalIntegral.integral_of_le hcd]
    refine integral_congr_ae (hg.prod_right_ae.mono fun t ht => ?_)
    simp only [he] at ht ⊢
    exact ih _ _ ht

theorem cube_integral (hcd : c ≤ d) (G : FieldOn (Fin n)) (base : Point (Fin n))
    (hi : IntegrableOn G (cube n c d)) :
    (∫ z in cube n c d, G z) =
      rectangle (fun _ => c) (fun _ => d) (List.finRange n) G base := by
  unfold IntegrableOn at hi
  rw [cube_measure] at hi ⊢
  exact product_integral hcd G base hi

end PhasePrices.Profile
