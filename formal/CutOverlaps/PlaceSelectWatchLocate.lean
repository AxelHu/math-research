import CutOverlaps.PlaceSelectWatchArray
import CutOverlaps.PacketGainBlProd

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
    {C t y ε θ : ℝ} {c : Locate.Atlas I V}

local notation "run" => RealMultipliers.word φ

variable [Nonempty X]

omit [Fintype A] [Nonempty X] in
theorem card (a : Target φ I M n X) (k : ℕ) :
    (Fintype.card (Row X k):ℝ) ≤ (2:ℝ)^(M*(n*k)) := by
  rw [pow_mul]
  exact_mod_cast (row_card a (d := k)).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem locate (pay : Locate.Budget d c C (n*k) (M*(n*k)) (E*(n*k)) v 0 T N)
    (g : Locate.Gaps (n*k) t y u) (lim : ⌈y⌉₊ ≤ 3*(n*k))
    (thin : ∀ w : Word q.R l, Locate.attr φ (q.row w) ≤ period (v+(3+1)*(n*k)))
    (power : Locate.Power (q.roll l) (fun w => run (q.row w) 0) v
      (period ((3*M+3+1)*(n*k)))) :
    ∃ bad : Set (Path q.R), MeasurableSet bad ∧
      q.paths.real bad ≤ 1/(Fintype.card (Row X k):ℝ) ∧
      ∀ w ∉ bad, ∀ C, 2 ≤ C → ∀ i j, Locate.Pair φ I
        (s.array k w i) (s.array k w j) (q.after k l w) (depth y) C
        (period (E*(n*k))*mesh (Row X k) (depth y)) (period (depth t+M*(n*k)+1)) := by
  choose D size good using fun w : Word q.R k =>
    pay.sample g (p₀ := M) rfl (card a k) lim (s.product (s.key ∘ w)) q.row thin power
  let B := {z : Word q.R k × Word q.R l | z.2 ∈ D z.1}
  have mb := (Set.toFinite B).measurableSet
  have joint := q.joint k l
  have le : ((q.roll k).prod (q.roll l)).real B ≤ 1/(Fintype.card (Row X k):ℝ) :=
    Localization.average (fun w => size w)
  exact ⟨_,joint.measurable mb,(joint.measureReal_preimage mb.nullMeasurableSet).le.trans le,
    fun w hw => good _ _ hw⟩

end Shield.Layout

end CutOverlaps.History.Sets
