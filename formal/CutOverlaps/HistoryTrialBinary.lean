import CutOverlaps.HistoryTailAlphabet
import CutOverlaps.HistoryTailBalance
import CutOverlaps.PacketGainSampleSeed

/-! Two distinct points of the invariant set give a binary separated
experiment on original words, with a whole bit recovered at a fixed scale. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

open Components

omit [Nonempty σ] in
theorem pair_points (live : K.Nonempty) (inv : Invariant G K)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y := by
  obtain ⟨x,hx⟩ := live
  obtain ⟨i,hi⟩ : ∃ i, G.map i x ≠ x := by
    by_contra! all
    exact moves ⟨x,x.property,all⟩
  exact ⟨G.restrict i x,inv i hx,x,hx,fun h => hi (congrArg Subtype.val h)⟩

theorem binary (D : Distortion.Data G.map Line.segment) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) (inv : Invariant G K)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x) :
    ∃ (p : Tail.Draw G) (n : ℕ), 1 ≤ p.info ∧ (∀ i, 0 < (p.piece i).length) ∧
      ∀ i j, ∀ v w, dist ((p.piece i).act v) ((p.piece j).act w) ≤ period n → i = j := by
  obtain ⟨x,hx,y,hy,ne⟩ := pair_points live inv moves
  have lim : Tendsto (fun n => 3*period n) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul 3
  obtain ⟨n,hn,small⟩ := ((eventually_ge_atTop 1).and
    (lim.eventually_lt_const (dist_pos.mpr ne))).exists
  let z : Bool → unitInterval := fun i => if i then x else y
  have mem : ∀ i, z i ∈ K := by rintro (_|_) <;> [exact hy; exact hx]
  choose U low _high t _ht eq using fun i => Tail.around D pre (mem i) hn
  let p : Tail.Draw G :=
    { A := Bool
      w := fun _ => 1/2
      positive := fun _ => by norm_num
      total := by norm_num
      piece := U }
  have close (i : Bool) (v : unitInterval) : dist (z i) ((U i).act v) ≤ period n := by
    rw [←eq i]
    exact (Tail.span _ _ _).trans (tolerance_anti (low i))
  refine ⟨p,n,p.info_lower ?_,?_,?_⟩
  · intro i
    norm_num [p,tolerance]
  · intro i
    have pos : (0:ℝ) < (U i).cost :=
      lt_of_lt_of_le (Nat.cast_pos.mpr hn) (low i)
    by_contra! bad
    have zero : (U i).length = 0 := Nat.eq_zero_of_le_zero bad
    have upper := Tail.cost_length (U i)
    rw [zero,Nat.cast_zero,zero_mul] at upper
    exact pos.not_ge upper
  · intro i j v w bound
    change dist ((U i).act v) ((U j).act w) ≤ period n at bound
    have tight : dist (z i) (z j) ≤ 3*period n := by
      have e := dist_triangle4 (z i) ((U i).act v) ((U j).act w) (z j)
      rw [dist_comm ((U j).act w) (z j)] at e
      linarith only [close i v,close j w,e,bound]
    cases i <;> cases j
    · rfl
    · exact False.elim (small.not_ge (by simpa [z,dist_comm] using tight))
    · exact False.elim (small.not_ge (by simpa [z] using tight))
    · rfl

end CutOverlaps.History.Trial
