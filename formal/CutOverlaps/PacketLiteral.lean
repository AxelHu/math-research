import CutOverlaps.PacketNested

/-! The old-cell experiment is the literal conditional distribution
of original sample indices on the Cartesian history. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory
variable {F T : Type*}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    {P : Measure F} [IsProbabilityMeasure P] {S : Set F}
    {Q : Measure T} [IsProbabilityMeasure Q] {f : T → F}

theorem local_average (h : localLaw P S Q f) (live : 0 < P.real S) (g : F → ℝ) :
    (∫ t, g (f t) ∂Q) = (∫ x in S, g x ∂P) / P.real S := by
  let a := Kernel.sample P S
  have eq := local_unique h (sample_law P S live)
  rw [←integral_map (measurable_of_finite f).aemeasurable
    (Integrable.of_finite (f := g)).aestronglyMeasurable,eq,
    integral_map (measurable_of_finite a.value).aemeasurable
      (Integrable.of_finite (f := g)).aestronglyMeasurable,
    a.integrate,←Kernel.mean P S live g]
  rfl

theorem local_mass (h : localLaw P S Q f) (live : 0 < P.real S) (B : Set F) :
    Q.real (f ⁻¹' B) = P.real (S ∩ B) / P.real S := by
  have eq := local_average h live (B.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator (Set.to_countable B).measurableSet,setIntegral_const,smul_eq_mul,
    mul_one,measureReal_def,Measure.restrict_apply (Set.to_countable B).measurableSet,
    Set.inter_comm] at eq
  rw [←integral_indicator_one (Set.to_countable _).measurableSet]
  exact eq

variable {E L : Type*} {m : ℕ} (p : Fin m → Law E)
    (D : Fin m → E → L) (x : Samples p)

def rows (i : Fin m) := partLaw (p i) (D i) (x i)

def original (y : Samples (rows p D x)) : Samples p :=
  fun i => (rowLaw (p i) (D i) (x i)).value (y i)

theorem rows_law :
    localLaw (Narrow.copies p) (cells p D x) (Narrow.copies (rows p D x)) (original p D x) :=
  local_pi p (rows p D x) _ _ (fun i => sample_law _ _ (row_live (p i) (D i) (x i)))

theorem rows_live : 0 < (Narrow.copies p).real (cells p D x) := by
  rw [cells,box_mass]
  exact prod_pos fun i _ => row_live (p i) (D i) (x i)

theorem rows_member (y : Samples (rows p D x)) : original p D x y ∈ cells p D x :=
  fun i _ => row_known (p i) (D i) (x i) (y i)

end CutOverlaps.Dictionary.Packet
