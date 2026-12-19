import JointCap.Average
import JointCap.PullPart

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable {P : V →L[ℝ] Y}

/-- Only values on the carrier are relevant to the test. -/
def Part.Supports (A : Part X P η) (f : Test V) : Prop :=
  ∀ x ∈ X, f.val x ≠ 0 → x ∈ A.piece

variable [BorelSpace V]

namespace Block

variable (B : Block μ K X P η T q v ρ)

def nextTest (i : B.family.I) (f : Test V) : Test V :=
  f.pull (B.family.measurable_atPoint i)

theorem supports_next {A : Part X P η} {f : Test V} (hf : A.Supports f)
    (hX : MeasurableSet X) (hη : 0 ≤ η) (i : B.family.I) :
    (B.descend hX hη i A).Supports (B.nextTest i f) :=
  fun x hx hn => ⟨hx, hf (B.family.atPoint i x) (B.preserves i hx) hn⟩

theorem test_step [IsProbabilityMeasure μ] {A : Part X P η} {f : Test V} (hf : A.Supports f)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 1 < q) (ht : T ≤ A.time) :
    normalizedMoment q v A.time (f.avg μ) ≤
      ∑ i, B.factor i * normalizedMoment q v (A.time - B.family.duration i)
        ((B.nextTest i f).avg μ) := by
  let S := Finset.univ.filter (Hit B.family X A.readout A.center (exp (-A.time)))
  have hsum : f.avg μ = ∑ i ∈ S, B.family.p i * (B.nextTest i f).avg μ := by
    rw [B.valid.avg f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hempty : (B.nextTest i f).avg μ = 0 := by
      apply Test.avg_zero
      filter_upwards [hμ] with x hx
      by_contra hn
      have he := A.inside (hf _ (B.preserves i hx) hn)
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, he⟩)
    rw [hempty, mul_zero]
  have hcost := B.capacity _ A.center _ A.near (exp_le_exp.mpr (neg_le_neg ht))
  have hm := charge_holder hq (fun i (_ : i ∈ S) => B.positive i)
    (fun i _ => B.cost_pos i) (fun i _ => (B.nextTest i f).avg_nonneg μ) hsum hcost
  simp_rw [factor, childFactor_mul]
  rw [← Finset.sum_mul, normalizedMoment]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine hm.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
  intro i _ _
  exact mul_nonneg (mul_pos (B.positive i) (exp_pos _)).le
    (Real.rpow_nonneg ((B.nextTest i f).avg_nonneg μ) q)

end Block

namespace Scheme

variable (D : Scheme μ K X η T q v ρ) (N : K → Measure V)

/-- The two domination inequalities allow endpoint certificates without
requiring a strict moment contraction. -/
structure Super : Prop where
  finite : ∀ P, IsFiniteMeasure (N P)
  base : ∀ P, μ ≤ N P
  step : ∀ P, D.transfer N P ≤ N P

variable [IsProbabilityMeasure μ]

theorem potential_super (hρ : ρ < 1) : D.Super D.potential :=
  ⟨D.finite_potential hρ, D.dominated, D.transfer_dominated⟩

end Scheme

end JointCap
