import CutOverlaps.HistoryOrientVisible

/-! At most one partial row is lost before the middle packets.
The entropy estimate for the remaining full row is input-uniform. -/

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

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

open MobiusOverlaps.Cuts (Word)
open Macro (seam depth width)

namespace Cut
variable (s : Cut q L T J)

theorem last_short [NeZero J] (h : Good d J δ n c c q.ν q.word) (z : s.Z) :
    Split.fee d (s.last z) ≤ ((n+c:ℕ):ℝ) := by
  let x : s.X := Classical.arbitrary _
  let t := (false,(0 : Fin J),false)
  have up := h.high (s.put ((x,t),z))
  rw [s.shape] at up
  rw [Nat.cast_add]
  unfold Split.fee at *
  linarith only [up,Split.loss_nn d (s.first x),Split.loss_nn d (link L T t),
    Split.cost_lower d (s.first x) (link L T t ++ s.last z),
    Split.cost_lower d (link L T t) (s.last z)]

theorem inner_profile [NeZero J] (pos : 0 ≤ δ)
    (h : Good d J δ n c c q.ν q.word) (p : ℕ) (hp : 0 < p)
    (le : N ≤ p*n) (hz : z ∈ K) :
    deficit (level (s.innerLaw p) (fun w => W (s.inner p w) z)) N J δ ≤
      ((n+c+p*(2*c):ℕ):ℝ) * (δ*J) := by
  have pre : Good d J δ 0 (n+c) 0 s.ν s.last := Good.aux (s.last_short h)
  have g := pre.concat pos (row_good q pos h p hp)
  rw [Nat.zero_add,Nat.zero_add] at g
  exact g.at_point hz le

theorem outer_depth (pos : 0 ≤ δ) (h : Good d J δ n c c q.ν q.word)
    (p : ℕ) (hp : 0 < p) (le : 2*N ≤ p*n) : Depth φ I N (s.outer p) := by
  intro x
  have pre := ((Nat.cast_le.mpr le).trans ((row_good q pos h p hp).low x.1))
  exact (pre.trans (le_add_of_nonneg_right (Split.loss_nn d (s.first x.2)))).trans
    (Split.cost_lower d _ _)

include s in
set_option maxHeartbeats 600000 in
theorem derivative [NeZero J] (pos : 0 ≤ δ)
    (h : Good d J δ n c c q.ν q.word) (p : ℕ) (hp : 0 < p)
    (le : 2*N ≤ p*n) (price : ((n+c+p*(2*c):ℕ):ℝ) * (δ*J) ≤ ε*N*J)
    (gain : Gain φ K I D L T δ η ε M J N) :
    ∃ label : Cells (Word q.R (M*Macro.width p)),
      (∀ u v, v ∈ label.atPoint u → ∀ z ∈ I, dist (W (q.row u) z) (W (q.row v) z) ≤ period N) ∧
      ∀ z ∈ K, (D-η)*N ≤ entropy (q.roll (M*Macro.width p)) univ
        (Lens.polar D N (fun v => deriv (W (q.row v)) z)) label := by
  have last : Depth φ I N (fun w : Word q.R p => q.row w) :=
    fun w => (Nat.cast_le.mpr le).trans ((row_good q pos h p hp).low w)
  have prof : Profile φ K (s.innerLaw p) (s.inner p) N J δ ε :=
    fun z hz => (s.inner_profile pos h p hp (by omega) hz).trans price
  obtain ⟨thin,rich⟩ := gain (s.outerLaw p) (q.roll p) (s.innerLaw p)
    (s.outer p) _ (s.inner p) (s.outer_depth pos h p hp le) last prof
  let o := s.all p M
  refine ⟨o.visible Prod.fst,fun u v eq _ hz => o.thin Prod.fst thin u v eq hz,?_⟩
  intro z hz
  rw [← o.read Prod.fst]
  exact rich z hz

end Cut

end CutOverlaps.History.Oriented
