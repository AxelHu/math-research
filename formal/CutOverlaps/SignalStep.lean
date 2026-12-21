import CutOverlaps.SignalLists

/-! One step of the band refinement. It is the proposal
probability, not the number of proposals, that pays for
the far alternative. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal
open Cells Components

variable {Ω M : Type*} [MeasurableSpace Ω] [Nonempty Ω] [MetricSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X O R : Cells Ω}
    {F : Ω → M} {r β t : ℝ} {m : ℕ}

def Resolves (R : Cells Ω) (F : Ω → M) (d : ℝ) :=
  ∀ x y, y ∈ R.atPoint x → dist (F y) (F x) ≤ d

theorem simple_count (nt : 0 ≤ t) :
    0 < ⌊1/(tolerance t/2)⌋₊ ∧ bits (1/⌊1/(tolerance t/2)⌋₊) ≤ t+1 := by
  let e := tolerance t/2
  have upper : e ≤ 1 := by
    have q := tolerance_anti nt
    have q' : tolerance 0 = 1 := by simp [tolerance]
    unfold e
    linarith
  have pos : 0 < e := half_pos (tolerance_pos t)
  have one : 0 < ⌊1/e⌋₊ := Nat.floor_pos.mpr (one_le_div pos |>.mpr upper)
  refine ⟨one,?_⟩
  have lb : e ≤ 1/⌊1/e⌋₊ := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr one),mul_comm]
    exact (le_div_iff₀ pos).mp (Nat.floor_le (by positivity : 0 ≤ 1/e))
  refine (Angles.bits_mono pos lb).trans_eq ?_
  have half : tolerance 1 = 1/2 := by simpa using tolerance_nat 1
  rw [show e = tolerance (t+1) by rw [Grid.tolerance_add,half]; unfold e; ring,
    Angles.bits_tolerance]

theorem step (h : X.refines R) (known : Knows X F)
    (tests : Tests μ X O R F r β (tolerance t / 2)) (pr : 0 < r)
    (pt : 0 < t) (pb : 0 < β) (pm : 0 < m) (full : Lists X R m) :
    ∃ Y : Cells Ω, X.refines Y ∧ Y.refines R ∧ Resolves Y F (4*r) ∧
      entropy μ univ Y R ≤ t+2+((1+cmi μ X O R)/(β*t))*bits (1/m) := by
  let q := pack (μ := μ) R known pr (half_pos (tolerance_pos t))
  obtain ⟨one,price⟩ := simple_count pt.le
  have mass := band_mass h known tests pt.le
  rw [mul_comm (β*t)] at mass
  refine ⟨q.report h known,(q.between h known).1,(q.between h known).2,
    fun _ _ same => q.precision h known pr same,?_⟩
  refine (q.price h known one pm full).trans (add_le_add ?_ ?_)
  · linarith only [price]
  · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (mul_pos pb pt)).mpr mass)
      (Grid.list_price_nonneg pm)

end CutOverlaps.Signal
