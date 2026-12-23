import CutOverlaps.ClockPacketScreen

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {d u k L : ℕ}
    {P Q R : Cells Ω} {g : Ω → Fin d → ℝ}

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {O : Cells Ω}
    {T : Set Ω} {β θ : ℝ} {b a v : ℕ}

open Dictionary.MetricCode

theorem observed_information {W : Cells Ω} (p : Q.refines P) (w : W.refines Q) (q : W.refines R) :
    cmi μ R O Q ≤ cmi μ W O P := by
  rw [cmi_symm,cmi_symm μ W,cmi,cmi]
  exact sub_le_sub (entropy_mono μ MeasurableSet.univ O p)
    (entropy_mono μ MeasurableSet.univ O
      (((snd _ _).trans w).pair ((snd _ _).trans q)))

theorem tree_price_bound {W : Cells Ω} (Y : ℕ → Cells Ω) (D : ℕ)
    (nest : ∀ j < D, (Y (j+1)).refines (Y j)) (root : (Y 0).refines P)
    (base : W.refines (Y 0)) (last : W.refines (Y D))
    {B C : ℝ} (nn : 0 ≤ C)
    (step : ∀ j < D, entropy μ univ (Y (j+1)) (Y j) ≤
      B + C * cmi μ (Y (j+1)) O (Y j)) :
    entropy μ univ (Y D) (Y 0) ≤ D*B + C*cmi μ W O P := by
  rw [← tree_cost μ Y D nest]
  apply (Finset.sum_le_sum (s := Finset.range D)
    (fun j hj => step j (Finset.mem_range.mp hj))).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,tree_information μ O Y D nest,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (observed_information root base last) nn)

theorem screened_price {W : Cells Ω} (Y : ℕ → Cells Ω) (D : ℕ)
    (read : ∀ j, Inspect P (Y j) g (v+j*(b+a)))
    (know : ∀ j, W.refines (Y j))
    (hb : 0 < β) (ub : β ≤ 1) (mT : MeasurableSet T) (bad : μ.real Tᶜ ≤ θ)
    (test : ∀ j < D, Distinguishes μ O (Y j) (Y (j+1)) T g (v+j*(b+a)+b) β) :
    entropy μ univ (Y D) (Y 0) ≤
      D * baseCost d (b+a) a θ + multiplier d (b+a) β * cmi μ W O P := by
  have one (j : ℕ) : Inspect (Y j) (Y (j+1)) g (v+j*(b+a)+(b+a)) := by
    have h := read (j+1)
    rw [Nat.succ_mul,←Nat.add_assoc] at h
    exact (read j).nested h (Nat.le_add_right _ _)
  refine tree_price_bound Y D (fun j _ => (one j).finer) (read 0).finer (know 0)
    (know D) (multiplier_nn _ _ hb) ?_
  intro j hj
  exact (test j hj).cost (one j) hb ub mT bad (fun x y h => (read j).range h)

end DistinctPressure.PacketGain.Clock
