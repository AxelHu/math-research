import CutOverlaps.DifferenceBridge

/-! On an actual bounded holomorphic system, every retained
proposal can be tested using a fixed finite list of prefixes.
No interpolation data are assumed. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Interpolate
open Components Angles Phase TestGeometry

variable {A K : Type*} [MeasurableSpace A] {g : A → ℂ → ℂ} {I J : Set ℂ}
    {r : RegularSystem g I J} [CompactSpace I]
    (s : Presentation r.inner K)

theorem enter [Fintype A] [Nonempty A] {ε : ℝ} (pos : 0 < ε) :
    ∃ m : ℕ, ∀ x : Path A, ∀ w, dist (s.point x) ((multiply r.inner m x).map w) ≤ ε := by
  obtain ⟨m,small⟩ := (r.shrinking.uniform pos).exists
  refine ⟨m,fun x w => ?_⟩
  have hit := small x (s.point (shift m x)) w
  rw [s.word m x] at hit
  exact hit.le

variable [Nonempty A] [MeasurableSingletonClass A] [Fintype A]

omit [MeasurableSingletonClass A] [MeasurableSpace A] [Fintype A] [CompactSpace I] in
theorem test_value (r : RegularSystem g I J) (n m : ℕ) (x y v : Path A) (w : I) :
    Guarded.offset g n x y (block 0 m v) w =
      difference g n x y ((multiply r.inner m v).map w) := by
  rw [Interpolate.offset,read_product,r.value]

include s in
theorem witnesses (d : Distortion.Data g I)
    (moves : Avoid.Moving r.inner) (z : I) : Guarded.Witnesses r z := by
  intro R _ u pu lt
  obtain ⟨q,v,B,big,all⟩ := locate s d moves z R pu lt
  have pb := zero_lt_one.trans_le big
  obtain ⟨m,close⟩ := enter s (by positivity : 0 < 1/(2*B^2))
  have high : 1 ≤ 2*B^2 := by linarith only [big,mul_le_mul_of_nonneg_right big pb.le]
  refine ⟨q,m,fun i => block 0 m (v i),2*B^2,high,?_⟩
  filter_upwards [all] with n good
  intro x y same far
  obtain ⟨i,h⟩ := good x y same far
  exact ⟨i,h.image big _ (close (v i)) z (test_value r n m x y (v i))⟩

end CutOverlaps.Interpolate
