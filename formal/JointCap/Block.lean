import JointCap.PullPart
import JointCap.Certificate

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C : ℝ} {ι : Type*}

/-- One legal choice of stopped block at the current reference map.
The charges can vary with the map. The exponents and time bounds are common. -/
structure Block (μ : Measure V) (K : Set (V →L[ℝ] Y)) (X : Set V)
    (P : V →L[ℝ] Y) (η T q v ρ : ℝ) where
  family : Family V
  costs : family.I → ℝ
  valid : family.Valid μ K
  positive : ∀ i, 0 < family.p i
  preserves : family.Preserves X
  duration : ∀ i, 1 ≤ family.duration i ∧ family.duration i ≤ T
  cost_pos : ∀ i, 0 < costs i
  budget : blockMoment family costs q v ≤ ρ
  capacity : ∀ (F : V → Y) (y : Y) (r : ℝ), Near X P F η → r ≤ exp (-T) →
    ∑ i ∈ Finset.univ.filter (Hit family X F y r), costs i ≤ 1

namespace Part

def moment (μ : Measure V) (q v : ℝ) (A : Part X P η) : ℝ :=
  normalizedMoment q v A.time (μ.real A.piece)

theorem moment_nonneg (A : Part X P η) : 0 ≤ A.moment μ q v :=
  mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (exp_pos _).le

def sameTime (s : Finset ι) (A : ι → Part X P η) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (A i).time = (A j).time

theorem terminal [IsProbabilityMeasure μ] (hq : 1 < q) (hv : 0 ≤ v)
    {s : Finset ι} {A : ι → Part X P η}
    (hd : Set.PairwiseDisjoint (↑s) (fun i => (A i).piece))
    (ht : ∀ i ∈ s, (A i).time ≤ T) :
    ∑ i ∈ s, (A i).moment μ q v ≤ exp ((q - 1) * (v * T)) := by
  have hs : (∑ i ∈ s, μ.real (A i).piece) ≤ 1 :=
    (sum_measureReal_le_measureReal_univ (μ := μ) (fun i _ => (A i).measurable) hd).trans_eq
      probReal_univ
  calc
    _ ≤ ∑ i ∈ s, μ.real (A i).piece * exp ((q - 1) * (v * T)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul _ _ (exp_pos _).le measureReal_nonneg
      · exact Real.rpow_le_self_of_le_one measureReal_nonneg measureReal_le_one hq.le
      · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ht i hi) hv) (sub_nonneg.mpr hq.le))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (exp_pos _).le hs

end Part

namespace Block

variable (B : Block μ K X P η T q v ρ)

def factor (i : B.family.I) := childFactor B.family B.costs q v i

theorem factor_pos (i : B.family.I) : 0 < B.factor i :=
  mul_pos (B.positive i) (exp_pos _)

theorem sum_factor : ∑ i, B.factor i ≤ ρ := B.budget

variable [BorelSpace V]

def descend (hX : MeasurableSet X) (hη : 0 ≤ η) (i : B.family.I)
    (A : Part X P η) : Part X (P.comp (B.family.U i)) η :=
  A.pull i hX hη B.preserves (B.valid.contract i)

theorem reduce (hX : MeasurableSet X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hη : 0 ≤ η)
    (hq : 1 < q) (A : Part X P η) (ht : T ≤ A.time) :
    A.moment μ q v ≤
      ∑ i, B.factor i * (B.descend hX hη i A).moment μ q v :=
  A.charge_moment hμ B.valid B.positive hq B.cost_pos
    (B.capacity _ _ _ A.near (exp_le_exp.mpr (neg_le_neg ht)))

end Block

end JointCap
