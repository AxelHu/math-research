import CutOverlaps.HistorySimAction
import CutOverlaps.FirstReport
import CutOverlaps.PairOpenWords

/-! Real homotheties on the plane and their induced maps on
every quotient. Orthogonal projection identifies the quotient
with the complement. The zero kernel keeps the full map, and
the whole plane leaves a single point. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

def factor (i : A) := (q.a i).re

def quotient (V : Plane (Fin 2)) (i : A) : Function.End (Space (Fin 2)) :=
  fun x => perpendicular V (q.factor i • x + q.translation i)

include real in
theorem signed (i : A) : (q.factor i:ℂ) = q.a i :=
  RealMultipliers.ofReal_re_of_im (real i)

include real in
theorem norm_factor (i : A) : |q.factor i| = q.radius i := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,q.signed real]
  rfl

include real in
theorem real_action (i : A) (x : Space (Fin 2)) :
    q.letter i x = q.factor i • x + q.translation i := by
  obtain ⟨z,rfl⟩ := embed.surjective x
  rw [q.step,translation,←map_smul,←map_add,Complex.real_smul,q.signed real]
  rfl

include real in
theorem quotient_bot : q.quotient ⊥ = q.letter := by
  funext i x
  rw [q.real_action real]
  change perpendicular ⊥ _ = _
  simp [perpendicular,Submodule.bot_orthogonal_eq_top,Submodule.starProjection_top]

theorem quotient_top (i : A) (x : Space (Fin 2)) : q.quotient ⊤ i x = 0 :=
  kills _ Submodule.mem_top

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def quotientRate (V : Plane (Fin 2)) := rateOf (q.quotient V) p

def cost (V : Plane (Fin 2)) := (finrank ℝ V:ℝ) + q.quotientRate p V / Natural.chi p q.marker

theorem quotient_nn (V : Plane (Fin 2)) : 0 ≤ q.quotientRate p V :=
  ge_of_tendsto (rate_limit (q.quotient V) p)
    (Eventually.of_forall fun _ => div_nonneg
      (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _))

theorem top_rate : q.quotientRate p ⊤ = 0 := by
  refine le_antisymm ?_ (q.quotient_nn p _)
  refine le_of_tendsto_of_tendsto (rate_limit (q.quotient ⊤) p)
    (Similarity.negligible (Fintype.card A)) (Eventually.of_forall ?_)
  intro n
  have same (x y : Path A) : multiply (q.quotient ⊤) n y = multiply (q.quotient ⊤) n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext z
      change multiply (q.quotient ⊤) n y (q.quotient ⊤ (y n) z) =
        multiply (q.quotient ⊤) n x (q.quotient ⊤ (x n) z)
      rw [ih,q.quotient_top,q.quotient_top]
  have refineLabel : (Similarity.counts A n).refines (productLabel (q.quotient ⊤) n) :=
    fun x y _ => (product_eq _ _ _ _).mpr (same x y)
  exact div_le_div_of_nonneg_right
    ((entropy_refinement p refineLabel).trans (Similarity.price p n)) (Nat.cast_nonneg _)

theorem top_cost : q.cost p ⊤ = 2 := by
  rw [cost,top_rate,zero_div,add_zero,finrank_top,finrank_euclideanSpace]
  simp

include real in
theorem bot_cost : q.cost p ⊥ = rateOf q.letter p / Natural.chi p q.marker := by
  rw [cost,quotientRate,q.quotient_bot real]
  simp

end CutOverlaps.History.Sim.Frame