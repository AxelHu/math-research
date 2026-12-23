import CutOverlaps.HistoryOrientAngular
import CutOverlaps.PlaceSelectSplitRate

/-! The extra precision required for replacing all derivative inputs
is bounded once the number of groups is chosen. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} (P : X → List A) (R : Y → List A) (B : Z → List A)
    (L : Bool → List A) (T : ℕ → Bool → List A)

variable {L} (p : LogPair φ V L) {n : ℕ}
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

def Depth (φ : A → ℂ → ℂ) (I : Set ℂ) (N : ℕ) (P : X → List A) :=
  ∀ x, ((2*N : ℕ) : ℝ) ≤ Split.loss φ I (P x)

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem Depth.short (dep : Depth φ I N P) (d : Disks.Ground F K D I V i r)
    (le : n + Split.reach d ≤ 2*N) : Short φ I n P :=
  fun x _ hz _ hw => Split.span d _ hz hw ((Nat.cast_le.mpr le).trans (dep x))

def Readable (d : Disks.Ground F K D I V i r) (p : LogPair φ V L)
    (η : ℝ) (m N : ℕ) :=
  paid (angular p m) η N ∧ ∃ n : ℕ, N ≤ n ∧ n + Split.reach d ≤ 2*N ∧
    ∃ C : ℝ, Smooth φ K n C ∧ 2*m*C*period n ≤ period N

theorem readable (pos : 0 < η) (m : ℕ) : ∀ᶠ N in atTop, Readable d p η m N := by
  obtain ⟨C,_,ok⟩ := smooth d
  have h : Tendsto (fun j => 2*m*C*period j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul (2*m*C)
  obtain ⟨e,pay⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨l,full⟩ := eventually_atTop.1 ok
  filter_upwards [eventually_paid (angular p m) pos,eventually_ge_atTop (e + Split.reach d),
    eventually_ge_atTop l] with N rate room late
  refine ⟨rate,N+e,by omega,by omega,C,full _ (by omega),?_⟩
  rw [Nat.add_comm N e,DistinctPressure.PacketGain.Clock.split_period,←mul_assoc]
  exact mul_le_of_le_one_left (period_pos _).le (le_of_lt pay)

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] in
theorem Readable.small (ok : Readable d p η m N) (pos : 0 < m)
    (first : Depth φ I N P) (u v : Record X Y Z J m) (known : v.1 = u.1) (hz : z ∈ I) :
    dist (W (composite P R B L T m u) z) (W (composite P R B L T m v) z) ≤ period N := by
  obtain ⟨_,_,le,room,_⟩ := ok
  exact (thin d P R B L T pos (first.short _ d room) u v known hz).trans (Jet.anti le)

theorem Readable.rich (ok : Readable d p η m N)
    (first : Depth φ I N P) (last : Depth φ I N R)
    (μ : Measure (Record X Y Z J m)) [IsProbabilityMeasure μ]
    (hz : z ∈ K)
    (input : (2-η/2)*N ≤ entropy μ univ
      (PlaneGain.planeLevel (signal P R B T D p) m N) (Dictionary.label Prod.fst)) :
    (D-η)*N ≤ entropy μ univ
      (Lens.polar D N (fun u => deriv (W (composite P R B L T m u)) z))
      (Dictionary.label Prod.fst) := by
  obtain ⟨price,n,_,room,C,sm,pay⟩ := ok
  refine polar_transfer μ _ _ (fun u => offset φ P R z u.1) _ ?_
    (fun u => angular_bound d P R B T p u z) ?_ (angular_nn d p m)
    (d.base.shape.imp And.left And.left) price input
  · intro x y h
    exact congrArg (offset φ P R z) (show y.1 = x.1 from h)
  intro u
  obtain ⟨v,h,close⟩ := chain_bound d P R B T p sm (first.short _ d room)
    (last.short _ d room) hz u
  exact ⟨v,h,close.trans pay⟩

end CutOverlaps.History.Oriented
