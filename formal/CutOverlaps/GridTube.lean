import CutOverlaps.ThickenedCells

/-! Compare a grid cell with an open ball at a typical output
point. The larger neighborhoods have uniformly bounded overlap. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X]
    {f : A → Action X} (s : Presentation f K) (p : Process A)

def nearBall (x : Path A) (L : ℕ) := s.point ⁻¹' Metric.ball (s.point x) (period L)

def tube (L : ℕ) (S : Set (Path A)) :=
  s.point ⁻¹' ⋃ y ∈ S, Metric.ball (s.point y) (period L)

theorem tube_self (L : ℕ) (S : Set (Path A)) : S ⊆ s.tube L S :=
  fun x hx => mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self (period_pos L)⟩

theorem tube_contains (L : ℕ) {x : Path A} {S : Set (Path A)} (hx : x ∈ S) :
    s.nearBall x L ⊆ s.tube L S :=
  fun _ hy => mem_iUnion₂.mpr ⟨x,hx,hy⟩

theorem tube_sum [Fintype K] [MeasurableSpace X] [BorelSpace X]
    (meas : Measurable s.point) (L : ℕ) :
    (∑ U ∈ (s.coding.cell 0 L).parts, p.law.real (s.tube L U)) ≤ boxes K 1 := by
  apply mass_of_overlap
  · intro U _
    exact (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))).measurableSet.preimage meas
  intro x
  obtain ⟨V,card,_,seen⟩ := spatial_cells s.coding L 1 x
  refine ⟨V,card,?_⟩
  intro U hU hit
  obtain ⟨y,inU,close⟩ := mem_iUnion₂.mp (show s.point x ∈
    ⋃ y ∈ U, Metric.ball (s.point y) (period L) from hit)
  rw [←(s.coding.cell 0 L).eq_of_mem hU inU]
  apply seen
  intro i
  rw [Nat.cast_one,one_mul]
  exact (s.upper x y i).trans (Metric.mem_ball.mp close).le

theorem tube_price [Fintype K] [MeasurableSpace X] [BorelSpace X]
    (meas : Measurable s.point) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂p.law, ∀ᶠ L : ℕ in atTop, bits (p.law.real ((s.coding.cell 0 L).atPoint x)) -
      bits (p.law.real (s.tube L ((s.coding.cell 0 L).atPoint x))) ≤ L*ε :=
  Moment.fixed he (fun L => enlarged_moment p _ _ (s.tube_self L) (s.tube_sum p meas L))

theorem fine_inside [Fintype K] (x : Path A) (L : ℕ) :
    (s.coding.cell 0 (L+2)).atPoint x ⊆ s.nearBall x L := by
  intro y h
  have near := s.lower x y _ (period_pos _).le (Coding.within_of_cell h)
  change s.point y ∈ Metric.ball (s.point x) (period L)
  rw [Metric.mem_ball,dist_comm]
  apply near.trans_lt
  rw [period_add,show period 2 = 1/4 by rw [period,tolerance_nat]; norm_num]
  linarith only [period_pos L]

end CutOverlaps.Phase.Presentation
