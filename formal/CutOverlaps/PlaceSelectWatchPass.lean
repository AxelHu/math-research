import CutOverlaps.PlaceSelectWatchTiming

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield.Layout
open DistinctPressure DistinctPressure.PacketGain CollisionSum Cells Decision

variable {M L j l₀ u v h N T B E J : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ}
    {a : Target φ I M n X} {q : Pack A} {W : Plan φ I M} (s : Layout W a q μ l₀ L)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {C t y ε θ : ℝ}

local notation "run" => RealMultipliers.word φ
variable [Nonempty X] {z x : ℝ} {w : ℕ}
local notation "Y" => (Subtype.val : K → ℂ)

variable {V₀ R F₀ H₀ G L₀ : ℕ} {ζ α : ℝ}
    (c : Locate.Atlas I V) (a₀ : Lens.Precision D (ε/10) θ)
    (small : ε < 1/2) (pos : 0 < ε) (live : 1 ≤ M)
    (reach : (3*M+5:ℕ) ≤ α*V₀)
    (long : 0 < L₀) (high : 2*d.data.maximum ≤ C)
    (pb : 0 < B) (many : (V₀+6:ℕ) ≤ (ε/10)/4*B)
    (rate : (G:ℝ)*L₀ ≤ (ε/10)/2*B)
    (low : q.Contracts φ I (B*n))
    (spread : q.Spread d.base n α E)
    (lists : ∀ N : ℕ, H₀*n ≤ N → Lens.Lists (q.seedLaw d.base) (Subtype.val : K → ℂ) N θ a₀.β)
    (gates : q.Macro φ I K D (B*n) F₀ G R a₀.η)

include small pos live reach long high pb many rate low spread lists gates

theorem pass (time : Watch.Timing d c a₀ C ζ M L B E R L₀ V₀ H₀ F₀ n x) :
    let k := ⌈x^2⌉₊
    ∃ j : ℕ, (j:ℝ) ≤ ε/10*k ∧
      (1-ε/10)*Cells.entropy q.paths univ (s.actual d.base k (depth ((2+ζ)*x)))
        (s.reveal k (depth x)) ≤ q.rowInfo d.base k j (s.reveal k (depth x)) ((2+5*ζ)*x)+6 := by
  intro k
  have base := time.pos
  have len := time.live
  have later : H₀*n ≤ L₀*(n*k) := by
    have step := Nat.mul_le_mul_left n time.list
    rw [Nat.mul_comm H₀]
    exact step.trans (Nat.le_mul_of_pos_left _ long)
  obtain ⟨list⟩ := lists _ later
  obtain ⟨j,count,label,short,near,rich⟩ := gates _ (LongRow.enough_scale n k long time.long)
  obtain ⟨few,cost,charge⟩ := LongRow.extra_count (by positivity : 0 < ε/10)
    (by linarith only [small]) many rate base pb time.many count
  let l := LongRow.extra (ε/10) k
  let gate := Lens.make d q.row high short near
  have paid := time.budget
  have early : n*k+((d.P*(L+L))*(n*k))+(R*(L₀*(n*k))+L₀*(n*k)) ≤ depth x := by
    refine le_trans ?_ time.width
    have cap := paid.cap
    dsimp [k] at *
    omega
  have thin := q.enough d cost base len low
  have power := q.power d paid.fixed time.excess reach spread thin
  refine ⟨l+j,charge,s.window d live base paid time.gaps time.last early few thin power
    a₀ high gate rfl (time.count _ Fintype.card_pos (card a k)) list ?_⟩
  exact fun y => rich y y.property

end Shield.Layout

end CutOverlaps.History.Sets
