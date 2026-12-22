import CutOverlaps.PairCurveFactor
import CutOverlaps.PairCurveAngles
import CutOverlaps.PairRemainder

/-! The pair signal has a uniform two-sided Lipschitz estimate
on the compact part of the real locus. Both choices have positive
mass, without needing equal masses. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Curve.Model
open TestGeometry Line.Swap Components

variable {A : Type*} [Nonempty A] {Ω Z : Set ℂ} {f : A → ℂ → ℂ}
    (m : Model Ω f) (d : Distortion.Data f Z)
    (origin : (0:ℂ) ∈ Z) (sub : Z ⊆ m.locus)

include d in
theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ {b} (W : Word A b), ∀ x ∈ Z, ∀ y ∈ Z,
      dist (observation f W x) (observation f W y) ≤ K * dist x y := by
  have nn := div_nonneg d.rate_nonneg (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le
  refine ⟨d.rate / Real.log 2 + 1,add_pos_of_nonneg_of_pos nn zero_lt_one,?_⟩
  intro b W x hx y hy
  exact (distortion d W hx hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

include d origin sub in
theorem variation {j : A} (moves : f j 0 ≠ 0) :
    ∃ l : ℕ, ∃ L : Bool → Word A l, Nonempty (Variation (scalar f Z L)) := by
  obtain ⟨a,l,T,c,pos,main⟩ := m.window d origin sub moves
  obtain ⟨K,hK,rate⟩ := uniform d
  have twice : 0 < 2*K := mul_pos zero_lt_two hK
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos pos) twice) d.small.2
  have small := (lt_div_iff₀' twice).mp hn
  let L := m.pair a T n
  refine ⟨_,L,⟨⟨c/2,2*K,half_pos pos,twice,?_⟩⟩⟩
  intro b W x hx y hy
  dsimp only [scalar]
  rw [←Real.dist_eq]
  constructor
  · have one (bit : Bool) :
        dist (observation f W (product f (L bit) x)) (observation f W (product f (L bit) y)) ≤
          K * (d.ρ ^ n * dist x y) := by
      have inside := forward d (L bit)
      refine (rate W _ (inside hx) _ (inside hy)).trans (mul_le_mul_of_nonneg_left
        ((contracts d (L bit) hx hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)) hK.le)
      exact pow_le_pow_of_le_one d.small.1.le d.small.2.le (Nat.le_add_right _ _)
    let R := m.remainder a T n W
    let g := fun t => reading (f a) (product f T t)
    have rem : dist (R x) (R y) ≤ c / 2 * dist x y := by
      unfold R remainder
      rw [dist_sub_right]
      refine ((sub_distance _ _ _ _).trans (add_le_add (one false) (one true))).trans ?_
      exact (show _ = 2*K*d.ρ^n * dist x y by ring).trans_le
        (mul_le_mul_of_nonneg_right small.le dist_nonneg)
    have inv := sub_distance (g x + R x) (R x) (g y + R y) (R y)
    rw [add_sub_cancel_right,add_sub_cancel_right] at inv
    rw [m.expansion d sub a T n W hx,m.expansion d sub a T n W hy]
    linarith only [main x hx y hy,inv,rem]
  rw [signal,signal]
  refine ((sub_distance _ _ _ _).trans
    (add_le_add (rate _ x hx y hy) (rate _ x hx y hy))).trans ?_
  exact le_of_eq (by ring)

include d origin sub in
theorem finite_angles [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Set ℂ} (r : Realized f E Unit) (coded : ∀ y, (r.observation.point y).val ∈ Z)
    (p : Process A) (hp : p.Positive) :
    Geometric.FiniteAngles p r.observation (Angles.modulus ℂ) := by
  obtain ⟨j,hj⟩ := m.family.moves _ m.center
  obtain ⟨l,L,⟨v⟩⟩ := m.variation d origin sub hj
  exact Curve.finite_angles d L origin m.fixes hj v r coded p hp

end CutOverlaps.Curve.Model