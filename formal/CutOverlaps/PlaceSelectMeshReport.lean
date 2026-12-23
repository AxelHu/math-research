import CutOverlaps.PlaceSelectMeshNearby
import CutOverlaps.PlaceSelectMeshCluster

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain CollisionSum

variable {M L d : ℕ} {X : Type*} [Fintype X] {μ : X → ℝ} {a : Target φ I M n X}
    {q : Pack A} {W : Plan φ I M}

namespace Layout

variable (s : Layout W a q μ l L)

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

local notation "run" => RealMultipliers.word φ

def maps (g : Row s.Filled d) (x : Row X d) : C(I,ℂ) :=
  ⟨fun z => run (s.product g x) z,
    ((F.hol _).continuousOn.mono p.base).restrict⟩

def report (d v : ℕ) (g : Row s.Filled d) (x : Row X d) : C(I,ℂ) :=
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  cluster (s.maps p g) M (n*d) v x

def actual (d v : ℕ) :=
  readTable s.key s.target (k := d) (fun z => s.report p d v z.1 z.2)

omit [Fintype A] in
theorem row_card (a : Target φ I M n X) : Fintype.card (Row X d) ≤ M^(n*d) := by
  rw [pow_mul]
  simpa only [Row,Fintype.card_fun,Fintype.card_fin] using
    Nat.pow_le_pow_left a.card d

variable {v : ℕ} {g : Row s.Filled d} {x y : Row X d}

theorem accurate (live : 1 ≤ M) (eq : s.report p d v g x = s.report p d v g y)
    {z : ℂ} (hz : z ∈ I) :
    dist (run (s.product g x) z) (run (s.product g y) z) ≤ period v := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  have h := cluster_diameter (s.maps p g) live (row_card a (d := d)) (t := v)
    (x := x) (y := y) eq
  exact (ContinuousMap.dist_le (period_pos v).le).mp h ⟨z,hz⟩

theorem gap (live : 1 ≤ M) (ne : s.report p d v g x ≠ s.report p d v g y) :
    ∃ z ∈ I, 2 * period (v+M*(n*d)+1) < dist (run (s.product g x) z) (run (s.product g y) z) := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  have h := cluster_gap (s.maps p g) live (j := n*d) (t := v) (x := x) (y := y) ne
  by_contra! low
  exact h.not_ge ((ContinuousMap.dist_le (mul_nonneg (by norm_num) (period_pos _).le)).mpr
    (fun z => low _ z.property))

theorem observed {x y : Path q.R} {t : ℕ}
    (same : y ∈ (s.reveal d t).atPoint x)
    (diff : y ∉ (s.actual p d v).atPoint x) (live : 1 ≤ M) :
    ∃ z ∈ I, 2 * period (v+M*(n*d)+1) <
      dist (composeMaps (q.map φ) d x z) (composeMaps (q.map φ) d y z) := by
  have h := ((s.reveal_at _ _ _).mp same).1
  change s.report p d v (s.key ∘ block 0 d y) (s.target ∘ block 0 d y) ≠
    s.report p d v (s.key ∘ block 0 d x) (s.target ∘ block 0 d x) at diff
  rw [h] at diff
  rw [←q.row_path,←q.row_path,s.row,s.row,h]
  exact s.gap p live (Ne.symm diff)

end Layout
end Shield

end CutOverlaps.History.Sets
