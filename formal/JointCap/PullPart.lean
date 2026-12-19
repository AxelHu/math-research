import JointCap.ChargeMoment

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! A measurable part of a tube and its exact pullback down one affine block. -/

open scoped Classical

variable [MeasurableSpace V] {X : Set V} {P : V →L[ℝ] Y} {η : ℝ}

structure Part (X : Set V) (P : V →L[ℝ] Y) (η : ℝ) where
  piece : Set V
  readout : V → Y
  center : Y
  time : ℝ
  measurable : MeasurableSet piece
  near : Near X P readout η
  inside : piece ⊆ Tube X readout center (exp (-time))

namespace Part

variable {a : Family V} {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {q v : ℝ}

/-- Restrict to the carrier in the child. This is needed even if the
original pieces live in the carrier: an affine map can have a large kernel. -/
def pre (A : Part X P η) (a : Family V) (i : a.I) :=
  X ∩ a.atPoint i ⁻¹' A.piece

theorem measure_pre (A : Part X P η) (hX : ∀ᵐ x ∂μ, x ∈ X) (i : a.I) :
    μ.real (A.pre a i) = μ.real (a.atPoint i ⁻¹' A.piece) := by
  apply measureReal_congr
  filter_upwards [hX] with x hx
  exact propext (and_iff_right hx)

theorem pre_disjoint {A B : Part X P η} (h : Disjoint A.piece B.piece) (i : a.I) :
    Disjoint (A.pre a i) (B.pre a i) := by
  rw [Set.disjoint_left] at h ⊢
  exact fun _ hx hy => h hx.2 hy.2

variable [BorelSpace V]

def pull (A : Part X P η) (i : a.I) (hX : MeasurableSet X) (hη : 0 ≤ η)
    (hx : a.Preserves X) (hu : ‖a.U i‖ ≤ 1) :
    Part X (P.comp (a.U i)) η where
  piece := A.pre a i
  readout := Pull a i A.readout
  center := exp (a.duration i) • A.center
  time := A.time - a.duration i
  measurable := hX.inter (A.measurable.preimage (a.measurable_atPoint i))
  near := A.near.pull hη hx i hu
  inside := by
    intro x hs
    have hd : dist (A.readout (a.atPoint i x)) A.center ≤ exp (-A.time) :=
      (A.inside hs.2).2
    refine ⟨hs.1, ?_⟩
    change dist (exp (a.duration i) • A.readout (a.atPoint i x))
      (exp (a.duration i) • A.center) ≤ exp (-(A.time - a.duration i))
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (exp_pos _), neg_sub,
      sub_eq_add_neg, exp_add]
    exact mul_le_mul_of_nonneg_left hd (exp_pos _).le

omit [BorelSpace V] in
theorem charge_moment (A : Part X P η) (hX : ∀ᵐ x ∂μ, x ∈ X)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hq : 1 < q)
    {c : a.I → ℝ} (hc : ∀ i, 0 < c i)
    (hS : ∑ i ∈ Finset.univ.filter
        (Hit a X A.readout A.center (exp (-A.time))), c i ≤ 1) :
    normalizedMoment q v A.time (μ.real A.piece) ≤
      ∑ i, childFactor a c q v i *
        normalizedMoment q v (A.time - a.duration i) (μ.real (A.pre a i)) := by
  let S := Finset.univ.filter (Hit a X A.readout A.center (exp (-A.time)))
  have hsum : μ.real A.piece = ∑ i ∈ S, a.p i * μ.real (A.pre a i) := by
    rw [ha.law _ A.measurable]
    simp_rw [← A.measure_pre hX]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hempty : A.pre a i = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx.1, A.inside hx.2⟩)
    simp [hempty]
  have haux := charge_holder hq (fun i (_ : i ∈ S) => hp i) (fun i _ => hc i)
    (fun i _ => measureReal_nonneg (μ := μ) (s := A.pre a i)) hsum hS
  simp_rw [childFactor_mul]
  rw [← Finset.sum_mul, normalizedMoment]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine haux.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
  intro i _ _
  exact mul_nonneg (mul_pos (hp i) (exp_pos _)).le
    (Real.rpow_nonneg measureReal_nonneg q)

end Part

end JointCap
