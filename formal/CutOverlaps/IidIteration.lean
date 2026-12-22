import CutOverlaps.IidSpelling
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Iterate the fixed measure identity on the closed interval. Values
of the given maps outside the interval need not be measurable. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Line.Iid
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ}

variable [Nonempty A] {f : A → ℝ → ℝ} (sys : Interval f)
    (μ : Measure segment) [IsProbabilityMeasure μ]

def action (i : A) (x : segment) : segment :=
  ⟨f i x,sys.forward i x.property⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem continuous_action (i : A) : Continuous (action sys i) :=
  ((sys.analytic i).continuousOn.comp_continuous continuous_subtype_val
    (fun x => x.property)).subtype_mk _

def Invariant : Prop :=
  μ = ∑ i, ν {i} • μ.map (action sys i)

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem integrate (fixed : Invariant ν sys μ) (g : segment → ℝ) (hg : Continuous g) :
    (∫ x, g x ∂μ) = ∑ i, ν.real {i} * ∫ x, g (action sys i x) ∂μ := by
  have ok (i : A) (_ : i ∈ Finset.univ) : Integrable g (ν {i} • μ.map (action sys i)) :=
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)).smul_measure
      (measure_ne_top ν _)
  change μ = _ at fixed
  conv_lhs => rw [fixed,integral_finset_sum_measure ok]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure,integral_map (continuous_action sys i).measurable.aemeasurable
    hg.aestronglyMeasurable]
  rfl

def walk (w : Word A n) (x : segment) : segment :=
  ⟨product f w x,compose_invariant sys.forward _ _ x.property⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem walk_snoc (w : Word A n) (a : A) (x : segment) :
    walk sys (Fin.snoc w a : Word A (n+1)) x = walk sys w (action sys a x) := by
  apply Subtype.ext
  change product f (Fin.snoc w a : Word A (n+1)) x = product f w (f a x)
  rw [← Fin.append_right_eq_snoc w (fun _ : Fin 1 => a),product_append,product_one]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem continuous_walk (w : Word A n) : Continuous (walk sys w) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    obtain ⟨⟨a,u⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+1) => A)).surjective w
    have e : walk sys (Fin.snoc u a : Word A (n+1)) = walk sys u ∘ action sys a :=
      funext (walk_snoc sys u a)
    exact e.symm ▸ ((ih u).comp (continuous_action sys a))

omit [MeasurableSingletonClass A] in
theorem iterate (fixed : Invariant ν sys μ) (g : segment → ℝ) (hg : Continuous g) (n : ℕ) :
    (∑ w : Word A n, weight ν w * ∫ x, g (walk sys w x) ∂μ) = ∫ x, g x ∂μ := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [weight,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    rfl
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => A)),
      Fintype.sum_prod_type,Finset.sum_comm,← ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integrate ν sys μ fixed (fun x => g (walk sys w x)) (hg.comp (continuous_walk sys w)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change weight ν (Fin.snoc w i : Word A (n+1)) *
      (∫ x, g (walk sys (Fin.snoc w i : Word A (n+1)) x) ∂μ) = _
    simp only [weight_snoc,walk_snoc,mul_assoc]

end CutOverlaps.Line.Iid
