import CutOverlaps.PlaceSelectMeshLayout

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

local notation "run" => RealMultipliers.word φ

def reveal (d t : ℕ) :=
  readTable s.key s.target (k := d) (fun z => (z.1, fun i => a.tag t (z.2 i)))

theorem known (d t : ℕ) : (CutOverlaps.words q.R d).refines (s.reveal d t) :=
  table_known _ _ _

theorem reveal_at (t : ℕ) (x y : Path q.R) :
    y ∈ (s.reveal d t).atPoint x ↔
      (s.key ∘ block 0 d y = s.key ∘ block 0 d x ∧
        ∀ j, a.tag t (s.target (block 0 d y j)) = a.tag t (s.target (block 0 d x j))) := by
  change (s.key ∘ block 0 d y,fun j => a.tag t (s.target (block 0 d y j))) =
    (s.key ∘ block 0 d x,fun j => a.tag t (s.target (block 0 d x j))) ↔ _
  simp only [Prod.mk.injEq,funext_iff]

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

include p

theorem keep (u : List A) : MapsTo (run u) I I := by
  induction u with
  | nil => exact mapsTo_id _
  | cons j u ih => exact fun _ hx => p.sys.forward j (p.sys.sub (ih hx))

theorem weak (u : List A) {z w : ℂ} (hz : z ∈ I) (hw : w ∈ I) :
    dist (run u z) (run u w) ≤ dist z w := by
  by_cases eq : z = w
  · simp [eq]
  cases u with
  | nil => exact le_rfl
  | cons j u => exact (Pack.strict p _ (by simp) (p.sys.sub hz) (p.sys.sub hw) eq).le

theorem close (live : 1 ≤ M) (g : s.Filled) {x y : X} {t : ℕ}
    (tag : a.tag t y = a.tag t x) {z : ℂ} (hz : z ∈ I) :
    dist (run (s.letter g x) z) (run (s.letter g y) z) ≤ period t := by
  simp only [letter,Shield.app]
  have h := keep p (s.guard g.1 g.2) hz
  exact (weak p _ (keep p _ h) (keep p _ h)).trans (a.near live tag.symm _ h)

theorem nearby (live : 1 ≤ M) (g : Row s.Filled d) {x y : Row X d} {t : ℕ}
    (tag : ∀ j, a.tag t (y j) = a.tag t (x j)) {z : ℂ} (hz : z ∈ I) :
    dist (run (s.product g x) z) (run (s.product g y) z) ≤ d * period t := by
  induction d with
  | zero => simp [product]
  | succ d ih =>
    let h := fun j : Fin d => g j.succ
    let u := run (s.product h (fun j => x j.succ)) z
    let v := run (s.product h (fun j => y j.succ)) z
    have tail : dist u v ≤ d * period t := ih h (fun j => tag j.succ)
    have hu : u ∈ I := keep p _ hz
    have hv : v ∈ I := keep p _ hz
    simp only [product,List.ofFn_succ,List.flatten_cons,Shield.app,Nat.cast_succ,add_mul,one_mul]
    exact (dist_triangle _ (run (s.letter (g 0) (x 0)) v) _).trans
      (add_le_add ((weak p _ hu hv).trans tail) (s.close p live _ (tag 0) hv))

theorem diameter (live : 1 ≤ M) (d : ℕ) (x : ℝ) :
    q.Uniform φ I (s.reveal d (depth x)) d (d * tolerance (Scale.resolution x)) := by
  intro u v h z hz
  obtain ⟨kg,kt⟩ := (s.reveal_at _ _ _).mp h
  rw [←q.row_path,←q.row_path,s.row,s.row,kg]
  exact (s.nearby p live _ (x := s.target ∘ block 0 d u)
    (y := s.target ∘ block 0 d v) kt hz).trans
      (mul_le_mul_of_nonneg_left (tolerance_anti (depth_ge _)) (Nat.cast_nonneg _))

end Layout
end Shield

end CutOverlaps.History.Sets
