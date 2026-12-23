import CutOverlaps.PacketGainSplitHit

/-! The guard witness on an arbitrary finite row of actual
products. Repeated spellings and zero inserted positions are
both allowed. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

variable {d l k m : ℕ} {S : SlotLaw G}
open CollisionSum
namespace Pattern
variable {r : Atlas G} (z : r.Reserve) (h : Pattern z.S d l)
    (a b : Fin d → Piece G) (w : Row (Word z.S.A l) d)
local notation "E" => z.positions d l

local notation "W" => Row (Word z.S.A l) d

theorem witness {ε : ℝ} {X V B : Type*}
    (x y : Row X d) (v : X → V) (report : W → Row X d → B)
    (nn : 0 ≤ ε) (hk : 0 < k)
    (cap : ∀ w, (h.product a w).length ≤ m)
    (cap' : ∀ w, (h.product b w).length ≤ m)
    (same : ∀ i, (a i).length = (b i).length)
    (near : ∀ i t, dist ((a i).act t) ((b i).act t) ≤ ε)
    (room : d*ε ≤ period (z.fees.need m))
    (apart : ∀ i, v (x i) ≠ v (y i) → ∃ t, 2*period k < dist ((a i).act t) ((b i).act t))
    (last : ∀ w, report w y = report w x → ∀ t : unitInterval,
      dist ((h.product a w).act t) ((h.product b w).act t) ≤
        period (z.fees.terminal m (z.M*(z.fees.amplify m (z.fees.D*m+k))))) :
    guardWitness (wordLaw (Line.Iid.weight z.S.ν (n := l)) d) report v (z.factor^l) x y := by
  let u := z.fees.D*m+k
  refine ⟨fun j w => h.active a b w u j,fun w _ i ne => h.fight a b w z (cap w) i (apart i ne),?_⟩
  intro s
  let hit (w : W) := report w y = report w x ∧ ∀ j ∈ s, h.active a b w u j
  apply z.test_numbered (m := m) (k := z.fees.amplify m u) hit s
  · intro w hw j hj
    obtain ⟨i,eq,_⟩ := hw.2 j hj
    exact ⟨i,eq⟩
  intro i hi
  exact h.insertions z a b nn (Nat.add_pos_right _ hk) cap cap' same near room hit
    (fun w hw => last w hw.1) i (fun _ hw => hw.2 _ hi)

end Pattern
end DistinctPressure.PacketGain.Guarding
