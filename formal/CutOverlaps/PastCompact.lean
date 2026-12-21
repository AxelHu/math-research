import CutOverlaps.PastOneChart

/-! The quotient gaps need only hold separately. Compactness is
applied to the *open neighbourhoods certified by one block*, not
to an asymptotic dimension or a measurable direction field. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
open Phase

theorem smaller {I : Type*} (T : Finset I) {a : ℝ} (g : I → ℝ)
    (high : ∀ i, a < g i) : ∃ w, a < w ∧ ∀ i ∈ T, w ≤ g i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨a+1,by linarith,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨w,lo,hi⟩ := ih
    refine ⟨min w (g i),lt_min lo (high i),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (hi _ mem)

theorem invariant_tail (hp : p.Positive) {α : ℝ} (ha : 1 ≤ α)
    (inv : ∀ u : Space K, ‖u‖ = 1 → invariantLine s u)
    (gap : ∀ u : Space K, ‖u‖ = 1 → ∃ D : ℝ, α-1 < D ∧
      Ball.Exact (p.law.map (sight r norm u)) D) :
    ∃ w, α-1 < w ∧ projectedTail p r norm w := by
  let I := {u : Space K // ‖u‖ = 1}
  have one (u : I) : ∃ w : ℝ, α-1 < w ∧ ∃ f : Chart A, viable p s w f ∧
      ∀ v : Space K, ‖v‖ = 1 → dist u.val v ≤ period f.d → permits s c f.d f.price v := by
    obtain ⟨D,hi,e⟩ := gap u.val u.property
    obtain ⟨w,low,less⟩ := exists_between hi
    exact ⟨w,low,one_chart p r norm _ hp u.property (inv _ u.property)
      ((sub_nonneg.mpr ha).trans_lt low) less e⟩
  choose t high F ok fits using one
  let U (i : I) := Metric.ball i.val (period (F i).d)
  have cover : Metric.sphere (0:Space K) 1 ⊆ ⋃ i, U i := by
    intro x hx
    have h : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,Metric.mem_ball_self (period_pos _)⟩
  obtain ⟨T,localCover⟩ := (isCompact_sphere (0:Space K) 1).elim_finite_subcover
    U (fun _ => Metric.isOpen_ball) cover
  obtain ⟨w,room,le⟩ := smaller T t high
  refine ⟨w,room,chart_tail p r norm (fun i : ↥T => F i.val) ?_ ?_⟩
  · intro i
    exact ⟨(ok _).1,(add_le_add (mul_le_mul_of_nonneg_right (le _ i.property)
      (Nat.cast_nonneg _)) le_rfl).trans (ok _).2⟩
  intro v hv
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp
    (localCover (show v ∈ Metric.sphere (0:Space K) 1 by simpa [Metric.mem_sphere] using hv))
  refine ⟨⟨i,hi⟩,fits i v hv ?_⟩
  rw [dist_comm]
  exact (Metric.mem_ball.mp h).le

end CutOverlaps.Dictionary.Past
